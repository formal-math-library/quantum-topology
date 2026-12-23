import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PinningPart2.ActionGrading
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PinningPart2.ClassTransport
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PinningPart2.CupProduct.Action
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PinningPart2.CupTransfer.Levels
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PinningPart2.LevelRestriction
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PinningPart2.LowestClass
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PinningPart2.ReachingFamily
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PinningPart2.WeightCount
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.SchubertCells.SchubertClasses

/-!
# The classes take enough values on a lowest vector

For an irreducible representation of the dual group whose object is `IC_μ`, let the lowest classes
of `IC_μ` reach the classes of the Schubert variety and let classes of the levels extend to the
affine Grassmannian. Every class of the Schubert variety at a high level is the restriction of a
class on the affine Grassmannian, and one that kills the lowest vector is zero there, so the values
on that vector have at least the rank of the cohomology of the Schubert variety, which is the number
of translations in the closed orbit and bounds the number of weights.

## Main results

* `SatakeTheory.exists_finset_card_weights_le_sum_finrank_values`: one representation.
* `SatakeTheory.IsReachingFamily.exists_count`: the vectors of a reaching family.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  CategoryTheory.FibreFunctor SatakePackage.CategoryTheory.FibreFunctor ClassicalLanglands
  DerivedGeometry LanglandsStatement LanglandsSatake HopfAlgebra Module

namespace SatakePackage.SatakeTheory

open _root_.SatakeTheory

open SatakePackage

attribute [local instance] zariskiTopologyPoints MatrixRealisation.smooth_latticeAmbient
  MatrixRealisation.isProper_latticeAmbient SheafOfModules.hasExt

/-- A relation between the vectors of `M` and those of a subspace `U` that is linear, defined at
every vector of `M` and relates only `0` to `0` shows that `M` is not larger than `U`. -/
theorem finrank_le_of_linearRelation {K : Type*} [Field K] {M N : Type*} [AddCommGroup M]
    [Module K M] [AddCommGroup N] [Module K N] [FiniteDimensional K N] (G : Submodule K (M × N))
    (U : Submodule K N) (htot : ∀ z, ∃ w, (z, w) ∈ G) (hU : ∀ z w, (z, w) ∈ G → w ∈ U)
    (hker : ∀ z, (z, (0 : N)) ∈ G → z = 0) : finrank K M ≤ finrank K U := by
  let f : G →ₗ[K] U := ((LinearMap.snd K M N).comp G.subtype).codRestrict U fun g =>
    hU g.1.1 g.1.2 g.2
  have hf : Function.Injective f := LinearMap.ker_eq_bot.1 ((Submodule.eq_bot_iff _).2
    fun g hg => by
      have h0 : g.1.2 = 0 := congrArg Subtype.val (LinearMap.mem_ker.1 hg)
      exact Subtype.ext (Prod.ext (hker g.1.1 (h0 ▸ g.2)) h0))
  have := Module.Finite.of_injective f hf
  refine le_trans ?_ (LinearMap.finrank_le_finrank_of_injective hf)
  refine le_trans (le_of_eq ?_) (LinearMap.finrank_range_le ((LinearMap.fst K M N).comp G.subtype))
  rw [LinearMap.range_eq_top.2 fun z => (htot z).elim fun w hw => ⟨⟨(z, w), hw⟩, rfl⟩, finrank_top]

section Transport

variable {k : Type u} [Field k] {B : Type u} [CommRing B] [HopfAlgebra k B] {C : Type*}
  [Category C] [Preadditive C] [Linear k C] {F : C ⥤ ModuleCat.{u} k} {S : FDComod k B ⥤ C}
  (β : S ⋙ F ≅ FDComod.forgetModule)

omit [Preadditive C] [Linear k C] in
/-- The transport to a representation is additive in the endomorphism. -/
theorem conjEnd_add (η η' : F ⟶ F) (V : FDComod k B) :
    conjEnd F β (η + η') V = conjEnd F β η V + conjEnd F β η' V :=
  map_add (overEquiv F β V).conj (η.app (S.obj V)).hom (η'.app (S.obj V)).hom

omit [Preadditive C] [Linear k C] in
/-- The transport to a representation scales with the endomorphism. -/
theorem conjEnd_smul (r : k) (η : F ⟶ F) (V : FDComod k B) :
    conjEnd F β (r • η) V = r • conjEnd F β η V :=
  map_smul (overEquiv F β V).conj r (η.app (S.obj V)).hom

end Transport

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
  [BraidedCategory (ρ.SatakeCategory P.toBorelTorus)]
  [(ρ.cohomology P.toBorelTorus γ).Monoidal]
  {S : FDComod k Hd ⥤ ρ.SatakeCategory P.toBorelTorus} [S.Braided]
  {β : S ⋙ ρ.cohomology P.toBorelTorus γ ≅ FDComod.forgetModule}
  {c : ρ.cohomology P.toBorelTorus γ ⟶ ρ.cohomology P.toBorelTorus γ}
  {wt : (ρ.cohomology P.toBorelTorus γ).Grading (X →+ ℤ)} {e₀ : PointDerivation k Hd}

set_option maxHeartbeats 1000000 in
-- the instances on the category of germs are found by unfolding
/-- **The classes take on a lowest vector values of at least as many dimensions as there are
weights.** -/
theorem exists_finset_card_weights_le_sum_finrank_values (hG : IsReductive k H)
    (hGd : IsReductive k Hd) (hγ : ∀ n, IsFundamentalClass (γ n))
    (hwt : ∀ A l, wt.part A l = ρ.closureWeightPart P.toBorelTorus γ A l)
    (hS : IsPinnedEquivalence (ρ.cohomology P.toBorelTorus γ)
      (fun A (l : Module.Dual ℤ X) => wt.part A l.toAddMonoidHom) c Pd.torus e₀ S β)
    {ι : Type u} [Fintype ι] {R : RootDatum ι (Module.Dual ℤ X) X} {b : R.Base}
    (hRd : Pd.HasBasedRootDatum R b) (hdeg : evalDegree k P.twoRho = twoRhoCheckMap k b)
    (hinj : ∀ a n, CupTransfer.IsPushInjective γ a n)
    (V : FDComod k Hd) [Simple V] {μ : Module.Dual ℤ X} (hμV : Pd.IsHighestWeight V μ)
    (hμ : P.IsDominant μ.toAddMonoidHom)
    (hIC : ρ.IsIntersectionCohomologySystem P.toBorelTorus μ.toAddMonoidHom (S.obj V))
    (hreach : ReachesSchubert ρ P.toBorelTorus μ.toAddMonoidHom)
    {l : Module.Dual ℤ X} {v : V} (hv : v ∈ FDComod.weightSpace Pd.torus V l) (hv0 : v ≠ 0)
    (hlow : ∀ χ, FDComod.weightSpace Pd.torus V χ ≠ ⊥ →
      R.toLinearMap l b.flip.twoRho ≤ R.toLinearMap χ b.flip.twoRho) :
    ∃ s : Finset ℕ, Nat.card {ψ : Module.Dual ℤ X // FDComod.weightSpace Pd.torus V ψ ≠ ⊥} ≤
      ∑ a ∈ s, finrank k (Submodule.span k {w : V |
        ∃ y ∈ Paired.grassmannianCohomology ρ γ a, ∃ η, Paired.IsActionOf ρ γ P.toBorelTorus y η ∧
          conjEnd (ρ.cohomology P.toBorelTorus γ) β η V v = w}) := by
  classical
  have hd := apply_twoRho_eq_of_evalDegree (P := P) hdeg
  obtain ⟨N₀, hN₀⟩ := hreach
  obtain ⟨N₁, hN₁⟩ := exists_forall_isSatakeModule_obj (S.obj V)
  obtain ⟨N₂, hN₂⟩ := id hIC
  obtain ⟨N, h0, h1, h2⟩ : ∃ N, N₀ ≤ N ∧ N₁ ≤ N ∧ N₂ ≤ N :=
    ⟨max N₀ (max N₁ N₂), le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _),
      (le_max_right _ _).trans (le_max_right _ _)⟩
  obtain ⟨hn, hsat⟩ := hN₁ N h1
  have hICN := hN₂ N h2
  -- the lowest vector is a non-zero class of the lowest degree
  obtain ⟨ν, v₁, -, hv₁0, -, hv₁, hνe, -, -, hsub⟩ :=
    exists_lowest_levelClass hG hγ hwt hS V hn hGd hRd hdeg rfl hμV
  obtain ⟨h₁, hh₁⟩ := exists_levelClass_eq_of_mem_weightSpace hG hγ hwt hS V hn hv
  have hh₁0 : h₁ ≠ 0 := fun h => hv0 (by rw [← hh₁, h, map_zero, map_zero]; rfl)
  have hle : l P.twoRho = -μ P.twoRho := by
    refine le_antisymm ?_ (le_of_not_gt fun hlt => ?_)
    · rw [← hνe, hd, hd]
      exact hlow ν ((Submodule.ne_bot_iff _).2 ⟨v₁, hv₁, hv₁0⟩)
    · exact hh₁0 ((hsub _ hlt).elim _ _)
  have hcls : ∀ e : ℤ, μ P.twoRho = e → ∃ h, (β.hom.app V).hom
      (levelClass ρ γ P.toBorelTorus (S.obj V) hn (-e) h) = v ∧ h ≠ 0 := by
    rintro _ rfl
    exact hle ▸ ⟨h₁, hh₁, hh₁0⟩
  -- the restriction to the Schubert variety
  have hne := (ρ.schubertPoints_nonempty_iff P.toBorelTorus).2 hICN.1
  obtain ⟨i, hi⟩ := exists_natural_closedRestriction
    (R := differentialOperatorSheaf (ρ.latticeAmbient N k)) (isClosed_grassmannianPart ρ N)
    (isClosed_closure (s := ρ.schubertPoints P.toBorelTorus N μ.toAddMonoidHom))
    (schubertVariety_subset_grassmannianPart ρ P.toBorelTorus N μ.toAddMonoidHom)
  obtain ⟨s, hs⟩ := exists_natCard_weightSpace_ne_bot_le_sum hG hγ hwt hS hμ hIC hne
    (isClosed_closure (s := ρ.schubertPoints P.toBorelTorus N μ.toAddMonoidHom))
  refine ⟨s, hs.trans (Finset.sum_le_sum fun a _ => ?_)⟩
  -- the values have the rank of the classes
  let U := Submodule.span k {w : V | ∃ y ∈ Paired.grassmannianCohomology ρ γ a, ∃ η,
    Paired.IsActionOf ρ γ P.toBorelTorus y η ∧ conjEnd (ρ.cohomology P.toBorelTorus γ) β η V v = w}
  let Rel : Paired.closedCohomology (ρ.latticeAmbient N k)
      (isClosed_closure (s := ρ.schubertPoints P.toBorelTorus N μ.toAddMonoidHom)) a × V → Prop :=
    fun q => ∃ y ∈ Paired.grassmannianCohomology ρ γ a, ∃ η, Paired.IsActionOf ρ γ
        P.toBorelTorus y η ∧
      (∀ m c', (y N m).1 (IntExt.precomp (k := k)
        (i.app (structureModuleOfDim (ρ.latticeAmbient N k) m))
        (structureModuleOfDim (ρ.latticeAmbient N k) m) _ c') = (q.1 m).1 c') ∧
      conjEnd (ρ.cohomology P.toBorelTorus γ) β η V v = q.2
  let G : Submodule k (_ × V) :=
    { carrier := {q | Rel q}
      add_mem' := by
        rintro q q' ⟨y, hy, η, hη, hr, hw⟩ ⟨y', hy', η', hη', hr', hw'⟩
        refine ⟨y + y', add_mem hy hy', η + η', hη.add hη', fun m c' => ?_, ?_⟩
        · exact congrArg₂ (· + ·) (hr m c') (hr' m c')
        · rw [conjEnd_add, LinearMap.add_apply, hw, hw']
          rfl
      zero_mem' := by
        obtain ⟨η, hη⟩ := exists_isActionOf (P := P.toBorelTorus)
          (zero_mem (Paired.grassmannianCohomology ρ γ a)) hγ
        refine ⟨(0 : k) • 0, by rw [zero_smul]; exact zero_mem _, (0 : k) • η, hη.smul 0,
          fun m c' => ?_, ?_⟩
        · rw [zero_smul]; rfl
        · rw [conjEnd_smul, zero_smul]; rfl
      smul_mem' := by
        rintro r q ⟨y, hy, η, hη, hr, hw⟩
        refine ⟨r • y, Submodule.smul_mem _ r hy, r • η, hη.smul r, fun m c' => ?_, ?_⟩
        · exact congrArg (r • ·) (hr m c')
        · rw [conjEnd_smul, LinearMap.smul_apply, hw]
          rfl }
  refine finrank_le_of_linearRelation G U (fun z => ?_) ?_ fun z hz => ?_
  · obtain ⟨y, hy⟩ := exists_classes_restr_schubertVarieties hG P.toBorelTorus ρ
      (fun _ : Unit => μ.toAddMonoidHom) (fun _ => hμ) (fun _ => hne)
      (fun _ _ _ _ _ => Subsingleton.elim _ _) (fun _ => i) (fun _ m => hi _) (fun _ => z)
    obtain ⟨x, hx, hxN⟩ := CupTransfer.exists_mem_grassmannianCohomology_eq hγ N
      (fun n _ => hinj a n) y
    obtain ⟨η, hη⟩ := exists_isActionOf (P := P.toBorelTorus) hx hγ
    exact ⟨_, x, hx, η, hη, fun m c' => by rw [hxN]; exact hy () m c', rfl⟩
  · rintro z w ⟨y, hy, η, hη, -, hw⟩
    exact Submodule.subset_span ⟨y, hy, η, hη, hw⟩
  · obtain ⟨y, hy, η, hη, hr, hw⟩ := hz
    refine funext fun m => Subtype.ext (LinearMap.ext fun c' => (hr m c').symm.trans ?_)
    refine (hcls _ (by exact rfl)).elim fun h hh => hη.restriction_schubertVariety_eq_zero hG hγ hμ
      (S.obj V) hn hsat hICN (fun n t u hsub' ht hu => hN₀ N h0 n _ hICN hsub' t u ht hu) h hh.2
      ((overEquiv _ β V).injective ?_) i m c'
    rw [map_zero, ← conjEnd_overEquiv]
    exact (congrArg _ hh.1).trans hw

set_option maxHeartbeats 1000000 in
-- the instances on the category of germs are found by unfolding
/-- **The count on the vectors of a reaching family.** -/
theorem IsReachingFamily.exists_count (hG : IsReductive k H) (hGd : IsReductive k Hd)
    (hγ : ∀ n, IsFundamentalClass (γ n))
    (hwt : ∀ A l, wt.part A l = ρ.closureWeightPart P.toBorelTorus γ A l)
    (hS : IsPinnedEquivalence (ρ.cohomology P.toBorelTorus γ)
      (fun A (l : Module.Dual ℤ X) => wt.part A l.toAddMonoidHom) c Pd.torus e₀ S β)
    {ι : Type u} [Fintype ι] {R : RootDatum ι (Module.Dual ℤ X) X} {b : R.Base}
    (hRd : Pd.HasBasedRootDatum R b) (hdeg : evalDegree k P.twoRho = twoRhoCheckMap k b)
    (hinj : ∀ a n, CupTransfer.IsPushInjective γ a n) {T₀ : TopFamily.{u, u} Pd b}
    {wgt : T₀.Idx → ℕ → Module.Dual ℤ X} (hT₀ : IsReachingFamily ρ P Pd S T₀ wgt)
    (q : T₀.Idx) (n : ℕ) :
    ∃ s : Finset ℕ,
      Nat.card {ψ : Module.Dual ℤ X // FDComod.weightSpace Pd.torus (T₀.obj q n) ψ ≠ ⊥} ≤
        ∑ a ∈ s, finrank k (Submodule.span k {w : T₀.obj q n |
          ∃ y ∈ Paired.grassmannianCohomology ρ γ a, ∃ η, Paired.IsActionOf ρ γ P.toBorelTorus y η ∧
            conjEnd (ρ.cohomology P.toBorelTorus γ) β η (T₀.obj q n) (T₀.vec q n) = w}) := by
  have := hT₀.simple q n
  obtain ⟨hv0, hline, hlow⟩ := hT₀.isLowestLine q n
  refine exists_finset_card_weights_le_sum_finrank_values hG hGd hγ hwt hS hRd hdeg hinj _
    (hT₀.isHighestWeight q n) (hT₀.isDominant q n) (hT₀.isSystem q n) (hT₀.reaches q n)
    (T₀.vec_mem q n) hv0 fun χ hχ => ?_
  rcases eq_or_ne χ (T₀.base q + n • T₀.ν) with rfl | hne
  · exact le_rfl
  · exact (hlow χ hχ hne).le

end SatakePackage.SatakeTheory

end
