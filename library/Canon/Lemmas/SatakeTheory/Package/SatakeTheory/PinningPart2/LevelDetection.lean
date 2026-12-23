import Mathlib.Algebra.EuclideanDomain.Defs
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PinningPart2.ActionGrading
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PinningPart2.LevelDescent
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PinningPart2.LevelRestriction
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PinningPart2.LowestClass
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PinningPart2.ReachingFamily

/-!
# Finitely many lowest vectors detect the classes of a level

For a reaching family of lowest vectors and classes of levels that restrict downwards, at each
level finitely many of the vectors detect classes: a class whose action kills them vanishes on
the Schubert varieties of their weights at a higher level, which contain the translations of the
level, and so it vanishes at the level.

## Main results

* `SatakeTheory.exists_detecting_vectors`
-/

noncomputable section

universe v u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  CategoryTheory.FibreFunctor SatakePackage.CategoryTheory.FibreFunctor ClassicalLanglands
  DerivedGeometry LanglandsStatement LanglandsSatake HopfAlgebra

namespace SatakePackage.SatakeTheory

open _root_.SatakeTheory

open SatakePackage

attribute [local instance] MatrixRealisation.smooth_latticeAmbient
  MatrixRealisation.isProper_latticeAmbient SheafOfModules.hasExt

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  {ρ : MatrixRealisation k H}
  [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))]
  [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))] {d : ℕ → ℕ}
  {γ : ∀ n, Abelian.Ext (structureModule (ρ.latticeAmbient (n + 1) k))
    ((pushforwardDModule (ρ.ambientInclusion n k)).obj (structureModule (ρ.latticeAmbient n k)))
    (d n)}
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] [ConnectedSpace (PrimeSpectrum Hd)]
  [Algebra.FiniteType k Hd]
  {P : Pinning k H X} {Pd : Pinning k Hd (Module.Dual ℤ X)}
  [MonoidalCategory (ρ.SatakeCategory P.toBorelTorus)]
  [SymmetricCategory (ρ.SatakeCategory P.toBorelTorus)]
  [(ρ.cohomology P.toBorelTorus γ).Braided]
  {S : FDComod k Hd ⥤ ρ.SatakeCategory P.toBorelTorus} [S.Braided]
  {β : S ⋙ ρ.cohomology P.toBorelTorus γ ≅ FDComod.forgetModule}
  {c : ρ.cohomology P.toBorelTorus γ ⟶ ρ.cohomology P.toBorelTorus γ}
  {wt : (ρ.cohomology P.toBorelTorus γ).Grading (X →+ ℤ)}

set_option maxHeartbeats 1000000 in
-- the two types of germs are compared by unfolding
omit [Algebra.FiniteType k Hd] [ConnectedSpace (PrimeSpectrum Hd)] in
/-- A non-zero vector of weight of value `e` at `2ρ` is the vector of a non-zero class of degree
`e` of a level. -/
theorem exists_levelClass_eq_overEquiv_symm (hG : IsReductive k H)
    (hγ : ∀ n, IsFundamentalClass (γ n))
    (hwt : ∀ A l, wt.part A l = ρ.closureWeightPart P.toBorelTorus γ A l)
    (hS : IsPinnedEquivalence (ρ.cohomology P.toBorelTorus γ)
      (fun A (l : Module.Dual ℤ X) => wt.part A l.toAddMonoidHom) c Pd.torus Pd.principalNilpotent
      S β)
    (V : FDComod k Hd) {m : ℕ} (hm : StableSystem.start (S.obj V).obj ≤ m) {l : Module.Dual ℤ X}
    {v : V} (hv : v ∈ FDComod.weightSpace Pd.torus V l) (hv0 : v ≠ 0) {e : ℤ}
    (he : l P.twoRho = e) :
    ∃ h, h ≠ 0 ∧ levelClass ρ γ P.toBorelTorus (S.obj V) hm e h = (overEquiv _ β V).symm v := by
  subst he
  obtain ⟨h, hh⟩ := exists_levelClass_eq_of_mem_weightSpace hG hγ hwt hS V hm hv
  refine ⟨h, fun h0 => hv0 ?_, ((overEquiv _ β V).eq_symm_apply).2 hh⟩
  rw [← hh, h0]
  exact (congrArg _ (map_zero _)).trans (map_zero _)

set_option maxHeartbeats 1000000 in
-- the two types of germs are compared by unfolding
/-- A lowest line of an irreducible representation of highest weight `μ` is the vector of a
non-zero class of degree `-⟨2ρ, μ⟩` of a level. -/
theorem exists_levelClass_eq_lowestLine (hG : IsReductive k H) (hGd : IsReductive k Hd)
    (hγ : ∀ n, IsFundamentalClass (γ n))
    (hwt : ∀ A l, wt.part A l = ρ.closureWeightPart P.toBorelTorus γ A l)
    (hS : IsPinnedEquivalence (ρ.cohomology P.toBorelTorus γ)
      (fun A (l : Module.Dual ℤ X) => wt.part A l.toAddMonoidHom) c Pd.torus Pd.principalNilpotent
      S β)
    {ι : Type u} [Fintype ι] {R : RootDatum ι (Module.Dual ℤ X) X} {b : R.Base}
    (hRd : Pd.HasBasedRootDatum R b) (hdeg : evalDegree k P.twoRho = twoRhoCheckMap k b)
    (V : FDComod k Hd) [Simple V] {μ l : Module.Dual ℤ X} (hμ : Pd.IsHighestWeight V μ) {v : V}
    (hv : IsLowestLine Pd.torus b V l v) {m : ℕ} (hm : StableSystem.start (S.obj V).obj ≤ m)
    {e : ℤ} (he : μ P.twoRho = e) :
    ∃ h, h ≠ 0 ∧ levelClass ρ γ P.toBorelTorus (S.obj V) hm (-e) h =
      (overEquiv _ β V).symm v := by
  subst he
  obtain ⟨hv0, hline, hlow⟩ := hv
  have hmem : v ∈ FDComod.weightSpace Pd.torus V l :=
    hline.symm ▸ Submodule.mem_span_singleton_self v
  obtain ⟨ν, w, hw0, hw, hν, -, hmin⟩ := exists_lowestWeight hGd hRd hμ
  obtain rfl : ν = l := by
    by_contra hne
    have h1 := hlow ν ((Submodule.ne_bot_iff _).2 ⟨w, hw, hw0⟩) hne
    have h2 := (hmin l ((Submodule.ne_bot_iff _).2 ⟨_, hmem, hv0⟩)).1
    omega
  exact exists_levelClass_eq_overEquiv_symm hG hγ hwt hS V hm hmem hv0
    (by rw [apply_twoRho_eq_of_evalDegree hdeg, apply_twoRho_eq_of_evalDegree hdeg, hν])

set_option maxHeartbeats 1000000 in
-- the instances on the category of germs are found by unfolding
/-- **At each level finitely many lowest vectors of a reaching family detect classes.** -/
theorem exists_detecting_vectors (hG : IsReductive k H) (hGd : IsReductive k Hd)
    (hγ : ∀ n, IsFundamentalClass (γ n))
    (hwt : ∀ A l, wt.part A l = ρ.closureWeightPart P.toBorelTorus γ A l)
    (hS : IsPinnedEquivalence (ρ.cohomology P.toBorelTorus γ)
      (fun A (l : Module.Dual ℤ X) => wt.part A l.toAddMonoidHom) c Pd.torus Pd.principalNilpotent
      S β)
    {ι : Type u} [Fintype ι] {R : RootDatum ι (Module.Dual ℤ X) X} {b : R.Base}
    (hRd : Pd.HasBasedRootDatum R b) (hdeg : evalDegree k P.twoRho = twoRhoCheckMap k b)
    {T₀ : TopFamily.{u, v} Pd b} {wgt : T₀.Idx → ℕ → Module.Dual ℤ X}
    (hT₀ : IsReachingFamily ρ P Pd S T₀ wgt)
    (hres : ∀ (a : ℕ), ∀ x ∈ Paired.grassmannianCohomology ρ γ a, ∀ n,
      CupTransfer.RestrictsAt γ n (x n) (x (n + 1))) (n : ℕ) :
    ∃ (Q : Finset T₀.Idx) (N : ℕ), ∀ (a : ℕ), ∀ x ∈ Paired.grassmannianCohomology ρ γ a,
      ∀ η, Paired.IsActionOf ρ γ P.toBorelTorus x η →
        (∀ q ∈ Q, (η.app (S.obj (T₀.obj q N))).hom
          ((overEquiv _ β (T₀.obj q N)).symm (T₀.vec q N)) = 0) → x n = 0 := by
  classical
  obtain ⟨hfin, -⟩ := exists_cellStrata hG P.toBorelTorus ρ n
  have := Fintype.ofFinite {l : X →+ ℤ // ρ.IsBounded n (P.toBorelTorus.loopPoint l)}
  obtain ⟨Q, N, hQ⟩ := hT₀.cofinal
    ((Finset.univ : Finset {l : X →+ ℤ // ρ.IsBounded n (P.toBorelTorus.loopPoint l)}).image
      Subtype.val)
  refine ⟨Q, N, fun a x hx η hη hkill => ?_⟩
  choose m₁ hm₁ using fun q => exists_forall_isSatakeModule_obj (S.obj (T₀.obj q N))
  choose m₂ hm₂ using fun q => hT₀.isSystem q N
  choose m₃ hm₃ using fun q => hT₀.reaches q N
  obtain ⟨m, hnm, hm⟩ : ∃ m, n ≤ m ∧ ∀ q ∈ Q, m₁ q + m₂ q + m₃ q ≤ m :=
    ⟨n + ∑ q ∈ Q, (m₁ q + m₂ q + m₃ q), Nat.le_add_right n _, fun q hq =>
      le_add_left (Finset.single_le_sum (f := fun q => m₁ q + m₂ q + m₃ q)
        (fun _ _ => Nat.zero_le _) hq)⟩
  have hle' : ∀ q ∈ Q, m₁ q ≤ m ∧ m₃ q ≤ m := fun q hq => by
    have := hm q hq
    omega
  have hb : ∀ q ∈ Q, ρ.IsIntersectionCohomology P.toBorelTorus m (wgt q N).toAddMonoidHom
      (StableSystem.obj (S.obj (T₀.obj q N)).obj m) := fun q hq =>
    hm₂ q m (by have := hm q hq; omega)
  refine CupTransfer.eq_zero_of_restr_schubertVarieties hγ hG (P := P.toBorelTorus) (hres a x hx)
    hnm (fun q : Q => (wgt q.1 N).toAddMonoidHom)
    (fun q => hT₀.isDominant q.1 N)
    (fun q => (ρ.schubertPoints_nonempty_iff P.toBorelTorus).2 (hb q.1 q.2).1)
    (fun l _ hl => ?_) fun q i _ p e => ?_
  · obtain ⟨q, hq, hle⟩ := hQ l (Finset.mem_image.2 ⟨⟨l, hl⟩, Finset.mem_univ _, rfl⟩)
    exact ⟨⟨q, hq⟩, hle N le_rfl⟩
  have hV := hm₁ q.1 m (hle' q.1 q.2).1
  have := hT₀.simple q.1 N
  exact (exists_levelClass_eq_lowestLine hG hGd hγ hwt hS hRd hdeg _
    (hT₀.isHighestWeight q.1 N) (hT₀.isLowestLine q.1 N) hV.1
    (by exact rfl)).elim fun h hh =>
      hη.restriction_schubertVariety_eq_zero hG hγ (hT₀.isDominant q.1 N) _ hV.1 hV.2
        (hb q.1 q.2) (fun n' s w hn' hs hw =>
          hm₃ q.1 m (hle' q.1 q.2).2 n' _ (hb q.1 q.2) hn' s w hs hw)
        h hh.1
        ((congrArg (η.app (S.obj (T₀.obj q.1 N))).hom hh.2).trans (hkill q.1 q.2)) i p e

end SatakePackage.SatakeTheory

end
