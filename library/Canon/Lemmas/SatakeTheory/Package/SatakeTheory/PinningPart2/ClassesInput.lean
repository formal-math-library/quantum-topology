import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Semisimple.WeightGrading
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PinningPart2.ActionGrading
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PinningPart2.ClassTransport
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PinningPart2.CupProduct.Action
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PinningPart2.LiftCount
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PinningPart2.RhoDegree
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PinningPart2.WeightShift

/-!
# The classes of the affine Grassmannian acting on the representations of the dual group

A pinned equivalence turns the action of the classes of the affine Grassmannian on cohomology into
natural endomorphisms of the representations of the dual group.  For a cofinal family of lowest
vectors, if at each level the values on finitely many of them detect a class, classes take enough
values on each of them and their values on finitely many are independent, then no non-zero class
acts by zero and every homogeneous vector of the centraliser of the principal nilpotent is the
image of a class.

## Main results

* `SatakeTheory.classes_of_topFamily`: the two clauses.
-/

noncomputable section

universe v u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  CategoryTheory.FibreFunctor SatakePackage.CategoryTheory.FibreFunctor

open ClassicalLanglands DerivedGeometry LanglandsStatement LanglandsSatake
  SatakePackage.LanglandsSatake HopfAlgebra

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
-- the instances on the category of germs are found by unfolding
/-- **No class acts by zero and the homogeneous vectors of the centraliser are images, from
detection, count and independence on a cofinal family of lowest vectors.** -/
theorem classes_of_topFamily (hG : IsReductive k H) (hGd : IsReductive k Hd)
    (hγ : ∀ n, IsFundamentalClass (γ n))
    (hwt : ∀ A l, wt.part A l = ρ.closureWeightPart P.toBorelTorus γ A l)
    (hS : IsPinnedEquivalence (ρ.cohomology P.toBorelTorus γ)
      (fun A (l : Module.Dual ℤ X) => wt.part A l.toAddMonoidHom) c Pd.torus Pd.principalNilpotent
      S β)
    (hpair : ∀ (a : ℕ) (x : Paired.LevelClasses ρ a) η, Paired.IsActionOf ρ γ P.toBorelTorus x η →
      ∀ A B : ρ.SatakeCategory P.toBorelTorus,
        let F := ρ.cohomology P.toBorelTorus γ
        let t := Functor.LaxMonoidal.μ F A B ≫ η.app (A ⊗ B) ≫ Functor.OplaxMonoidal.δ F A B
        t ≫ (c.app A ▷ F.obj B) = (c.app A ▷ F.obj B) ≫ t)
    {ι : Type u} [Fintype ι] {R : RootDatum ι (Module.Dual ℤ X) X} {b : R.Base}
    (hRd : Pd.HasBasedRootDatum R b) (hdeg : evalDegree k P.twoRho = twoRhoCheckMap k b)
    (T₀ : TopFamily.{u, v} Pd b) (hsimple : ∀ q n, Simple (T₀.obj q n))
    (hdetect : ∀ n, ∃ (Q : Finset T₀.Idx) (N : ℕ), ∀ (a : ℕ), ∀ x ∈
        Paired.grassmannianCohomology ρ γ a,
      ∀ η, Paired.IsActionOf ρ γ P.toBorelTorus x η →
        (∀ q ∈ Q, (η.app (S.obj (T₀.obj q N))).hom
          ((overEquiv _ β (T₀.obj q N)).symm (T₀.vec q N)) = 0) → x n = 0)
    (hcount : ∀ q n, ∃ s : Finset ℕ,
      Nat.card {ψ : Module.Dual ℤ X // FDComod.weightSpace Pd.torus (T₀.obj q n) ψ ≠ ⊥} ≤
        ∑ a ∈ s, Module.finrank k (Submodule.span k {v : T₀.obj q n |
          ∃ y ∈ Paired.grassmannianCohomology ρ γ a, ∃ η, Paired.IsActionOf ρ γ P.toBorelTorus y η ∧
            conjEnd _ β η (T₀.obj q n) (T₀.vec q n) = v}))
    (hsplit : ∀ (a : ℕ) (Q : Finset T₀.Idx) (n : ℕ) (y : T₀.Idx → Paired.LevelClasses ρ a),
      (∀ q, y q ∈ Paired.grassmannianCohomology ρ γ a) →
      ∃ z ∈ Paired.grassmannianCohomology ρ γ a, ∀ q ∈ Q, ∀ η η',
        Paired.IsActionOf ρ γ P.toBorelTorus z η → Paired.IsActionOf ρ γ P.toBorelTorus (y q) η' →
          conjEnd _ β η (T₀.obj q n) (T₀.vec q n) = conjEnd _ β η' (T₀.obj q n) (T₀.vec q n)) :
    (∀ (a : ℕ), ∀ x ∈ Paired.grassmannianCohomology ρ γ a,
      Paired.IsActionOf ρ γ P.toBorelTorus x 0 → x = 0) ∧
    ∀ (a : ℕ) (ξ : PointDerivation k Hd), ξ ∈ principalCentralizer Pd →
      ξ ∈ rhoEigenspace Pd.torus (evalDegree k P.twoRho) (a : k) →
      ∃ x ∈ Paired.grassmannianCohomology ρ γ a, Paired.IsLieAlgebraImage ρ γ
          P.toBorelTorus S β x ξ := by
  refine ⟨fun a x hx h0 => funext fun n => ?_, fun a ξ hξ hξa => ?_⟩
  · obtain ⟨Q, N, h⟩ := hdetect n
    exact h a x hx 0 h0 fun q _ => rfl
  have := hG.1
  have := hS.isMonoidal
  have hshift : ∀ (a : ℕ) (x : Paired.LevelClasses ρ a) η, Paired.IsActionOf ρ γ
    P.toBorelTorus x η →
      ∀ A l, ∀ v ∈ wt.part A l, (η.app A).hom v ∈
        ⨆ (l' : X →+ ℤ) (_ : l' P.twoRho = l P.twoRho + a), wt.part A l' :=
    fun a x η h A l v hv => app_mem_biSup_twoRho wt (fun B e => by
      simp only [hwt]
      exact biSup_closureWeightPart_eq ρ P.toBorelTorus γ hG hγ B e) η a
      (fun B e w hw => h.app_mem_part hγ B e hw) A l hv
  let D : ClassAction T₀
      (fun a n => Paired.closedCohomology (ρ.latticeAmbient n k)
          (isClosed_grassmannianPart ρ n) a) :=
    { C := Paired.grassmannianCohomology ρ γ
      act := fun a x T => ∃ η, Paired.IsActionOf ρ γ P.toBorelTorus x η ∧
        ∀ V, T V = conjEnd (ρ.cohomology P.toBorelTorus γ) β η V
      Obj := fun n => {V | StableSystem.start (S.obj V).obj ≤ n ∧
        ρ.IsSatakeModule P.toBorelTorus n (StableSystem.obj (S.obj V).obj n)}
      exists_act := fun a x hx => by
        obtain ⟨η, hη⟩ := exists_isActionOf (P := P.toBorelTorus) hx hγ
        exact ⟨_, η, hη, fun V => rfl⟩
      act_sub := by
        rintro a x x' T T' ⟨η, hη, hT⟩ ⟨η', hη', hT'⟩
        refine ⟨η - η', ?_, fun V => ?_⟩
        · have h := hη.add (hη'.smul (-1 : k))
          rwa [neg_one_smul, neg_one_smul, ← sub_eq_add_neg, ← sub_eq_add_neg] at h
        · change T V - T' V = _
          rw [hT, hT']
          exact LinearMap.ext fun y => by
            obtain ⟨z, rfl⟩ := (overEquiv _ β V).surjective y
            rw [LinearMap.sub_apply, conjEnd_overEquiv, conjEnd_overEquiv, conjEnd_overEquiv,
              ← map_sub]
            rfl
      natural := by
        rintro a x T - ⟨η, -, hT⟩ V W f
        rw [hT, hT]
        exact conjEnd_natural _ β η f
      degree := by
        rintro a x T - ⟨η, hη, hT⟩ V
        rw [hT]
        refine lie_torusLie_of_shift Pd.torus _ _ V _ fun χ v hv => ?_
        rw [← hS.map_weight V χ] at hv
        obtain ⟨w, hw, rfl⟩ := hv
        have h := Submodule.mem_map_of_mem (f := (β.hom.app V).hom) (hshift a x η hη _ _ w hw)
        refine (conjEnd_overEquiv _ β η V w).symm ▸ SetLike.le_def.1 ?_ h
        rw [Submodule.map_iSup]
        refine iSup_le fun l' => ?_
        rw [Submodule.map_iSup]
        refine iSup_le fun hl' => ?_
        have hχ : twoRhoCheckMap k b l'.toIntLinearMap = twoRhoCheckMap k b χ + (a : k) := by
          rw [← hdeg]
          have h' : ((l' P.twoRho : ℤ) : k) = ((χ P.twoRho + (a : ℤ) : ℤ) : k) := congrArg _ hl'
          simpa using h'
        refine le_trans ?_ (le_iSup₂ l'.toIntLinearMap hχ)
        rw [← hS.map_weight V l'.toIntLinearMap]
        rfl
      commute := by
        rintro a x T - ⟨η, hη, hT⟩ V W
        rw [hT]
        exact conjEnd_commute_rTensor _ β η c Pd.principalNilpotent
          (fun V v => LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (hS.map_endomorphism V)) v)
          (hpair a x η hη) V W
      local_eq := by
        rintro a n x x' T T' - - ⟨η, hη, hT⟩ ⟨η', hη', hT'⟩ hxx' V hV
        rw [hT, hT']
        exact congrArg (fun f => (overEquiv _ β V).conj (ModuleCat.Hom.hom f))
          (hη.app_eq_of_eq hγ hη' hxx' (S.obj V) hV.1 hV.2)
      fill := fun V => by
        obtain ⟨n, hn⟩ := exists_forall_isSatakeModule_obj (S.obj V)
        exact ⟨n, hn n le_rfl⟩
      mem_of_pairs := fun a x h n M hM hV e v => by
        obtain ⟨y, hy, h₁, h₂⟩ := h n
        obtain ⟨v', hv'⟩ := hy n M hM hV e v
        exact ⟨v', h₁ ▸ h₂ ▸ hv'⟩
      detect := fun n => by
        obtain ⟨Q, N, h⟩ := hdetect n
        refine ⟨Q, N, ?_⟩
        rintro a x T hx ⟨η, hη, hT⟩ h0
        refine h a x hx η hη fun q hq => (overEquiv _ β (T₀.obj q N)).injective ?_
        rw [map_zero, ← conjEnd_overEquiv, LinearEquiv.apply_symm_apply, ← hT]
        exact h0 q hq }
  have hsmul : ∀ {a} (r : k) {x T}, x ∈ D.C a → D.act a x T →
      D.act a (r • x) fun V => r • T V := by
    rintro a r x T - ⟨η, hη, hT⟩
    exact ⟨r • η, hη.smul r, fun V => (congrArg (r • ·) (hT V)).trans
      (map_smul (overEquiv _ β V).conj r (η.app (S.obj V)).hom).symm⟩
  have hvalues : ∀ (a : ℕ) (q : T₀.Idx) (n : ℕ), D.values a (T₀.vec q n) =
      Submodule.span k {v : T₀.obj q n | ∃ y ∈ Paired.grassmannianCohomology ρ γ a, ∃ η,
        Paired.IsActionOf ρ γ P.toBorelTorus y η ∧
          conjEnd _ β η (T₀.obj q n) (T₀.vec q n) = v} := fun a q n => by
    refine congrArg (Submodule.span k) (Set.ext fun v => ⟨?_, ?_⟩)
    · rintro ⟨y, hy, T, ⟨η, hη, hT⟩, rfl⟩
      exact ⟨y, hy, η, hη, by rw [hT]⟩
    · rintro ⟨y, hy, η, hη, rfl⟩
      exact ⟨y, hy, _, ⟨η, hη, fun V => rfl⟩, rfl⟩
  obtain ⟨x, hx, T, ⟨η, hη, hT⟩, hxξ⟩ := D.exists_act_eq_differential_of_count hsmul hGd hRd
    hsimple (fun q n => by
      obtain ⟨s, hs⟩ := hcount q n
      exact ⟨s, hs.trans_eq (Finset.sum_congr rfl fun a _ => by rw [hvalues])⟩)
    (fun Q n y hy => by
      obtain ⟨z, hz, h⟩ := hsplit a Q n y hy
      refine ⟨z, hz, fun q hq T T' => ?_⟩
      rintro ⟨η, hη, hT⟩ ⟨η', hη', hT'⟩
      rw [hT, hT']
      exact h q hq η η' hη hη')
    hξ (hdeg ▸ hξa)
  refine ⟨x, hx, η, hη, fun V => ModuleCat.hom_ext (LinearMap.ext fun v => ?_)⟩
  change overEquiv _ β V ((η.app (S.obj V)).hom v) = _
  rw [← conjEnd_overEquiv, ← hT, hxξ]
  rfl

end SatakePackage.SatakeTheory

end
