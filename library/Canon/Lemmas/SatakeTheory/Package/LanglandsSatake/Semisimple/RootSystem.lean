import Canon.Lemmas.ClassicalLanglands.Schubert.Bridge.Dominance
import Canon.Lemmas.ClassicalLanglands.Schubert.Bridge.RootDatum
import Canon.Lemmas.LanglandsSatake.Semisimple.Data

/-!
# The weight system of a reductive group

The simple coroots of `(G, B, T)` in the cocharacters, with the simple roots as forms, are a
weight system.  Its cone is the monoid of the positive coroots, so it gives the dominance order,
its dominant vectors are the dominant cocharacters, and the sum of the positive roots pairs to
`2` with each of its vectors.

## Main results

* `LanglandsSatake.exists_weightSystem`: the weight system.
-/

universe u

noncomputable section

open LanglandsSatake

namespace SatakePackage.LanglandsSatake

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X]

/-- **The weight system of `(G, B, T)`**: finitely many simple coroots, the forms being
evaluation at the simple roots, with cone the positive coroots and dominant vectors the dominant
cocharacters. -/
theorem exists_weightSystem (hG : HopfAlgebra.IsReductive k H)
    (P : HopfAlgebra.BorelTorus k H X) :
    ∃ (I : Type u) (_ : Fintype I) (S : WeightSystem I (X →+ ℤ)) (α : I → X),
      Function.Injective α ∧ Set.range α = P.simpleRoots ∧
      (∀ i l, S.form i l = l (α i)) ∧ (∀ i, P.IsCoroot (α i) (S.root i)) ∧
      (∀ i, S.root i P.twoRho = 2) ∧
      S.cone = AddSubmonoid.closure P.positiveCoroots ∧
      ∀ l, l ∈ S.dominant ↔ P.IsDominant l := by
  classical
  have := hG.1
  obtain ⟨ι, _, D, b, F, -, -, -, _, hev, -, -, -, hbrd, hpos⟩ := P.exists_cellDatum hG
  have hform : ∀ (i : ι) (l : X →+ ℤ), D.P.root' i l = l (D.P.root i) := fun i l => hev _ l
  let S : WeightSystem b.support (X →+ ℤ) :=
    { root := fun i => D.P.coroot i
      form := fun i => D.P.root' i
      linearIndependent_root := b.linearIndepOn_coroot
      linearIndependent_form := by
        refine LinearMap.linearIndependent_iff
          (f := D.P.toLinearMap) (LinearMap.ker_eq_bot.2 fun x y h => ?_) |>.2 b.linearIndepOn_root
        refine (Module.evalEquiv ℤ X).injective (LinearMap.ext fun φ => ?_)
        have := DFunLike.congr_fun h φ.toAddMonoidHom
        rwa [hev, hev] at this
      form_root_self := fun i => D.P.root_coroot_two i
      form_root_nonpos := fun i j hij => by
        have h := b.pairingIn_le_zero_of_ne (Subtype.coe_injective.ne hij) i.2 j.2
        have e : (D.P.pairingIn ℤ i j : ℤ) = D.P.root' i (D.P.coroot j) := by
          simpa using D.P.algebraMap_pairingIn ℤ i.1 j.1
        exact e ▸ h }
  have hdom : ∀ l, l ∈ S.dominant ↔ P.IsDominant l := fun l => by
    rw [HopfAlgebra.BorelTorus.isDominant_iff hev hpos]
    exact ⟨fun h j hj => h ⟨j, hj⟩, fun h i => h i i.2⟩
  have hcone : S.cone = AddSubmonoid.closure P.positiveCoroots := by
    have hrange : Set.range S.root = D.P.coroot '' b.support := by
      ext; simp [S]
    have h : S.cone = b.corootCone := congrArg AddSubmonoid.closure hrange
    ext c
    rw [h, ← sub_zero c, ← HopfAlgebra.BorelTorus.dominanceLE_iff hev hbrd hpos]
    rfl
  refine ⟨b.support, inferInstance, S, fun i => D.P.root i,
    D.P.root.injective.comp Subtype.coe_injective, ?_, fun i l => hform i l,
    fun i => HopfAlgebra.BorelTorus.isCoroot_coroot hev hbrd i,
    fun i => HopfAlgebra.BorelTorus.coroot_twoRho hev hpos i.2, hcone, hdom⟩
  rw [← hbrd.image_support]
  ext; simp

end SatakePackage.LanglandsSatake
