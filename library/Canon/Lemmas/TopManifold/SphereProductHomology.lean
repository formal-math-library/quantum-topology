/-
The second homology of the product of two 2-spheres.
-/
import Canon.Lemmas.SingularHomology.DoubleMayerVietoris
import Canon.Lemmas.SingularHomology.FirstHomologyUnion
import Canon.Lemmas.SingularHomology.Rank
import Canon.Lemmas.SingularHomology.SphereClass
import Canon.Lemmas.SingularHomology.SphereTopology
import Mathlib.LinearAlgebra.Basis.Defs

/-!
# The second homology of `S² × S²`

The two projections identify `H₂(S² × S²; ℤ)` with `H₂(S²; ℤ) × H₂(S²; ℤ)`, so the two factor
spheres through any point carry a basis.

## Main results

* `SingularHomology.SphereProduct.bijective_proj`: the projections give the isomorphism.
* `SingularHomology.SphereProduct.exists_basis`: the basis of the two spheres.
* `SingularHomology.SphereProduct.nontrivial_homology_two`: the second homology is not zero.
-/

open CategoryTheory AlgebraicTopology Metric Set Topology

noncomputable section

namespace SingularHomology

/-- The second integral singular homology of a space. -/
abbrev integralH2 (X : Type) [TopologicalSpace X] :=
  ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X)

/-- The map induced on the second integral homology. -/
abbrev integralH2Map {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) :
    integralH2 X →ₗ[ℤ] integralH2 Y :=
  (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map
    (TopCat.ofHom f)).hom

/-- A simply connected factor does not change the first homology. -/
theorem integralH1.bijective_map_fst {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [PathConnectedSpace X] [SimplyConnectedSpace Y] :
    Function.Bijective (integralH1.map (ContinuousMap.fst : C(X × Y, X))) := by
  obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
  obtain ⟨y₀⟩ := (inferInstance : Nonempty Y)
  let s : C(X, X × Y) := ⟨fun x => (x, y₀), by fun_prop⟩
  have hs : ∀ z, integralH1.map (ContinuousMap.fst : C(X × Y, X)) (integralH1.map s z) = z := by
    intro z
    rw [← integralH1.map_comp_apply, show ContinuousMap.fst.comp s = ContinuousMap.id X from rfl,
      integralH1.map_id, LinearMap.id_apply]
  refine ⟨(injective_iff_map_eq_zero _).2 fun c hc => ?_, fun z => ⟨_, hs z⟩⟩
  suffices c ∈ LinearMap.range (integralH1.map s) by
    obtain ⟨z, rfl⟩ := this
    rw [hs] at hc
    rw [hc, map_zero]
  obtain ⟨p, rfl⟩ := Hurewicz.loopClass_surjective (B₀ := ModuleCat.of ℤ (ULift.{0} ℤ))
    ULift.moduleEquiv ((x₀, y₀) : X × Y) c
  induction p using Additive.rec with | ofMul p =>
  obtain ⟨γ, hγ⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath p)
  let q : Path (x₀, y₀) (x₀, y₀) := (γ.map continuous_fst).prod (Path.refl y₀)
  have hq : γ.Homotopic q := by
    obtain ⟨F⟩ := SimplyConnectedSpace.paths_homotopic (γ.map continuous_snd) (Path.refl y₀)
    have h : Path.Homotopic ((γ.map continuous_fst).prod (γ.map continuous_snd)) q :=
      ⟨Path.Homotopic.prodHomotopy (Path.Homotopy.refl _) F⟩
    rwa [show (γ.map continuous_fst).prod (γ.map continuous_snd) = γ from Path.ext rfl] at h
  have hp : p = FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q) :=
    (hγ.symm.trans (Path.Homotopic.Quotient.eq.2 hq) : _)
  rw [hp]
  exact integralH1.loopClass_mem_range_map
    (Function.LeftInverse.isEmbedding (f := Prod.fst) (fun _ => rfl) continuous_fst (by fun_prop))
    q fun t => ⟨(γ.map continuous_fst) t, rfl⟩

namespace SphereProduct

/-- The factor of the product: the unit sphere of `ℝ³`. -/
abbrev Factor : Type := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- The first projection. -/
abbrev proj₁ : C(Factor × Factor, Factor) := ContinuousMap.fst

/-- The second projection. -/
abbrev proj₂ : C(Factor × Factor, Factor) := ContinuousMap.snd

/-- A composite on the second homology. -/
theorem map_comp_apply {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (g : C(Y, Z)) (f : C(X, Y)) (x : integralH2 X) :
    (integralH2Map (g.comp f)) x = (integralH2Map g) ((integralH2Map f) x) := by
  unfold integralH2Map
  rw [show TopCat.ofHom (g.comp f) = TopCat.ofHom f ≫ TopCat.ofHom g from rfl, Functor.map_comp]
  rfl

/-- The identity on the second homology. -/
theorem map_id_apply {X : Type} [TopologicalSpace X] (x : integralH2 X) :
    (integralH2Map (ContinuousMap.id X)) x = x := by
  unfold integralH2Map
  rw [show TopCat.ofHom (ContinuousMap.id X) = 𝟙 (TopCat.of X) from rfl,
    CategoryTheory.Functor.map_id]
  rfl

/-- A constant map of the sphere kills the second homology. -/
theorem map_eq_zero_of_const (f : C(Factor, Factor)) (hf : ∃ y, ∀ x, f x = y)
    (z : integralH2 Factor) : integralH2Map f z = 0 :=
  singularHomologyFunctor_map_eq_zero_of_const _ two_ne_zero f hf z

/-- The sphere without two antipodal points is path-connected. -/
theorem pathConnectedSpace_compl_pair (v : Factor) :
    PathConnectedSpace ↥(({v}ᶜ : Set Factor) ∩ {-v}ᶜ) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
  have h : IsPathConnected ({0}ᶜ : Set (ℝ ∙ (v : EuclideanSpace ℝ (Fin 3)))ᗮ) := by
    refine isPathConnected_compl_singleton_of_one_lt_rank ?_ 0
    rw [← Module.finrank_eq_rank,
      Submodule.finrank_orthogonal_span_singleton (n := 2) (ne_zero_of_mem_unit_sphere v)]
    norm_num
  have := isPathConnected_iff_pathConnectedSpace.1 h
  exact (Metric.sphereComplPairHomeomorph v).symm.surjective.pathConnectedSpace
    (Metric.sphereComplPairHomeomorph v).symm.continuous

/-- **The two projections identify the second homology of `S² × S²`.** -/
theorem bijective_proj :
    Function.Bijective fun x : integralH2 (Factor × Factor) =>
      ((integralH2Map proj₁) x,
        (integralH2Map proj₂) x) := by
  let v : Factor := ⟨EuclideanSpace.single 0 1, by simp⟩
  let M : ModuleCat.{0} ℤ := ModuleCat.of ℤ (ULift.{0} ℤ)
  let s : C(Factor, Factor × Factor) := ⟨fun x => (x, v), by fun_prop⟩
  let t : C(Factor, Factor × Factor) := ⟨fun x => (v, x), by fun_prop⟩
  refine ⟨?_, fun ⟨a, b⟩ => ⟨(integralH2Map s) a + (integralH2Map t) b, ?_⟩⟩
  swap
  · simp only [map_add, ← map_comp_apply]
    rw [show proj₁.comp s = ContinuousMap.id Factor from rfl,
      show proj₂.comp t = ContinuousMap.id Factor from rfl,
      map_id_apply, map_id_apply, map_eq_zero_of_const _ ⟨v, fun _ => rfl⟩,
      map_eq_zero_of_const _ ⟨v, fun _ => rfl⟩,
      add_zero, zero_add]
  suffices hinj : ∀ x : integralH2 (Factor × Factor), (integralH2Map proj₁) x = 0 →
      (integralH2Map proj₂) x = 0 → x = 0 by
    intro x y h
    obtain ⟨h1, h2⟩ := Prod.mk.injEq .. ▸ h
    refine sub_eq_zero.1 (hinj (x - y) ?_ ?_) <;> rw [map_sub, sub_eq_zero]
    exacts [h1, h2]
  intro x hx1 hx2
  let A : Set (Factor × Factor) := ({v}ᶜ : Set Factor) ×ˢ univ
  let B : Set (Factor × Factor) := ({-v}ᶜ : Set Factor) ×ˢ univ
  let C₀ : Set Factor := ({v}ᶜ : Set Factor) ∩ {-v}ᶜ
  have hcov : ({v}ᶜ : Set Factor) ∪ {-v}ᶜ = univ := by
    refine eq_univ_iff_forall.2 fun p => ?_
    by_cases h : p = v
    · exact Or.inr fun h' => ne_neg_of_mem_unit_sphere ℝ v (h.symm.trans h')
    · exact Or.inl h
  have hW : IsCoverSquare (C₀ ×ˢ univ) A B (univ : Set (Factor × Factor)) :=
    ⟨isOpen_compl_singleton.prod isOpen_univ, isOpen_compl_singleton.prod isOpen_univ,
      by simp only [A, B, C₀, prod_inter_prod, inter_self],
      by simp only [A, B, ← union_prod, hcov, univ_prod_univ]⟩
  have hS : IsCoverSquare C₀ ({v}ᶜ : Set Factor) {-v}ᶜ univ :=
    ⟨isOpen_compl_singleton, isOpen_compl_singleton, rfl, hcov⟩
  let x' := (univHomologyEquiv (X := Factor × Factor) M 2).symm x
  -- the boundary of `x'` dies, as that of its first projection does
  have hfst : subspaceHomologyMap M proj₁
      (hW.mapsTo_union hS (fun p hp => hp.1) (fun p hp => hp.1)) 2 x' = 0 := by
    refine (univHomologyEquiv M 2).injective ?_
    rw [map_zero]
    refine (univHomologyEquiv_map M _ 2 x').trans ?_
    rw [show univHomologyEquiv M 2 x' = x from LinearEquiv.apply_symm_apply _ _]
    exact hx1
  have hbd : hW.bd M 1 x' = 0 := by
    have hzero : subspaceHomologyMap M proj₁
        (hW.mapsTo_inter hS (fun p hp => hp.1) (fun p hp => hp.1)) 1 (hW.bd M 1 x') = 0 := by
      rw [← hW.bd_map M hS _ (fun p hp => hp.1) (fun p hp => hp.1) 1 x', hfst, map_zero]
    have := pathConnectedSpace_compl_pair v
    have : SimplyConnectedSpace Factor := EuclideanSpace.simplyConnectedSpace_sphere (n := 2) le_rfl
    let e : ↥(C₀ ×ˢ (univ : Set Factor)) ≃ₜ C₀ × Factor :=
      (Homeomorph.Set.prod C₀ univ).trans
        ((Homeomorph.refl _).prodCongr (Homeomorph.Set.univ Factor))
    have he : Function.Injective
        (integralH1.map (e : C(↥(C₀ ×ˢ (univ : Set Factor)), C₀ × Factor))) :=
      Function.LeftInverse.injective
        (g := integralH1.map (e.symm : C(C₀ × Factor, ↥(C₀ ×ˢ (univ : Set Factor))))) fun z => by
        refine (integralH1.map_comp_apply _ _ z).symm.trans ?_
        rw [Homeomorph.symm_comp_toContinuousMap, integralH1.map_id, LinearMap.id_apply]
    let r : C(↥(C₀ ×ˢ (univ : Set Factor)), C₀) := restrictPair proj₁
      (hW.mapsTo_inter hS (fun p hp => hp.1) (fun p hp => hp.1))
    have hr : (ContinuousMap.fst : C(C₀ × Factor, C₀)).comp
        (e : C(↥(C₀ ×ˢ (univ : Set Factor)), C₀ × Factor)) = r := ContinuousMap.ext fun _ => rfl
    refine (injective_iff_map_eq_zero _).1 he _ ?_
    refine (injective_iff_map_eq_zero _).1 integralH1.bijective_map_fst.1 _ ?_
    rw [← integralH1.map_comp_apply, hr]
    exact hzero
  obtain ⟨a, b, hab⟩ := (hW.bd_eq_zero_iff M 1 x').1 hbd
  -- a class of a piece comes from the second factor
  have hpiece : ∀ (w : Factor)
      (z : subspaceHomology M (({w}ᶜ : Set Factor) ×ˢ (univ : Set Factor)) 2),
      univHomologyEquiv M 2 (subspaceHomologyIncl M (subset_univ _) 2 z) ∈
        LinearMap.range (integralH2Map t) := by
    intro w z
    have := Metric.contractibleSpace_sphere_compl_singleton w
    obtain ⟨e⟩ := ContractibleSpace.hequiv_unit ({w}ᶜ : Set Factor)
    let g : ContinuousMap.HomotopyEquiv ↥(({w}ᶜ : Set Factor) ×ˢ (univ : Set Factor)) Factor :=
      ((Homeomorph.Set.prod ({w}ᶜ : Set Factor) univ).toHomotopyEquiv.trans
        (e.prodCongr (Homeomorph.Set.univ Factor).toHomotopyEquiv)).trans
        (Homeomorph.punitProd Factor).toHomotopyEquiv
    let incl : C(↥(({w}ᶜ : Set Factor) ×ˢ (univ : Set Factor)), Factor × Factor) :=
      ⟨Subtype.val, continuous_subtype_val⟩
    let c : Factor := (g.invFun v).1.1
    obtain ⟨u, hu⟩ := (singularHomologyLinearEquivOfHomotopyEquiv M 2 g).symm.surjective z
    refine ⟨u, ?_⟩
    have hh : (incl.comp g.invFun).Homotopic t := by
      have : PathConnectedSpace Factor := EuclideanSpace.pathConnectedSpace_sphere 1
      obtain ⟨γ⟩ := PathConnectedSpace.joined c v
      have he : incl.comp g.invFun = ⟨fun y => (c, y), by fun_prop⟩ := by
        ext y <;> rfl
      rw [he]
      exact ⟨⟨⟨fun q => (γ q.1, q.2), by fun_prop⟩, fun _ => Prod.ext γ.source rfl,
        fun _ => Prod.ext γ.target rfl⟩⟩
    have h2 := congrArg (fun φ => (ModuleCat.Hom.hom φ) u)
      (singularHomologyFunctor_map_eq_of_homotopic M 2 (f := TopCat.ofHom (incl.comp g.invFun))
        (g := TopCat.ofHom t) hh)
    rw [← h2, ← hu]
    let j : C(↥(({w}ᶜ : Set Factor) ×ˢ (univ : Set Factor)), ↥(univ : Set (Factor × Factor))) :=
      restrictPair (ContinuousMap.id (Factor × Factor)) (subset_univ _)
    let k : C(↥(univ : Set (Factor × Factor)), Factor × Factor) :=
      Homeomorph.Set.univ (Factor × Factor)
    change (integralH2Map (incl.comp g.invFun)) u =
      (integralH2Map k) ((integralH2Map j) ((integralH2Map g.invFun) u))
    rw [← map_comp_apply, ← map_comp_apply]
    rfl
  have hx : x ∈ LinearMap.range (integralH2Map t) := by
    rw [show x = univHomologyEquiv M 2 x' from (LinearEquiv.apply_symm_apply _ _).symm, ← hab,
      map_sub]
    exact Submodule.sub_mem _ (hpiece v a) (hpiece (-v) b)
  obtain ⟨u, rfl⟩ := hx
  rw [← map_comp_apply, show proj₂.comp t = ContinuousMap.id Factor
    from rfl, map_id_apply] at hx2
  rw [hx2, map_zero]

/-- The factor spheres through a point carry a basis of the second homology. -/
theorem exists_basis (v : Factor) :
    ∃ b : Module.Basis (Fin 1 ⊕ Fin 1) ℤ (integralH2 (Factor × Factor)),
      IsSurfaceClass ((univ : Set Factor) ×ˢ ({v} : Set Factor)) (b (.inl 0)) ∧
        IsSurfaceClass (({v} : Set Factor) ×ˢ (univ : Set Factor)) (b (.inr 0)) := by
  obtain ⟨g, hgen, hg⟩ := exists_isSurfaceClass_sphere_iff
  obtain ⟨e⟩ := nonempty_singularHomology_sphere_linearEquiv (R := ℤ)
    (ModuleCat.of ℤ (ULift.{0} ℤ)) (d := 2) (by norm_num)
  have hg0 : (e g).down ≠ 0 := by
    obtain ⟨m, hm⟩ := hgen (e.symm (ULift.up 1))
    intro h0
    have := congrArg (fun z => (e z).down) hm
    simp [h0] at this
  have hsmul : ∀ m : ℤ, (e (m • g)).down = m * (e g).down := fun m => by simp
  let s : C(Factor, Factor × Factor) := ⟨fun x => (x, v), by fun_prop⟩
  let t : C(Factor, Factor × Factor) := ⟨fun x => (v, x), by fun_prop⟩
  -- the coordinates in the classes of the two spheres
  let φ : (Fin 1 ⊕ Fin 1 → ℤ) →ₗ[ℤ] integralH2 (Factor × Factor) :=
    (LinearMap.toSpanSingleton ℤ _ ((integralH2Map s) g)).comp (LinearMap.proj (Sum.inl 0)) +
      (LinearMap.toSpanSingleton ℤ _ ((integralH2Map t) g)).comp (LinearMap.proj (Sum.inr 0))
  have happly : ∀ c, φ c = c (.inl 0) • (integralH2Map s) g + c (.inr 0) • (integralH2Map t) g :=
      fun _ => by
    simp only [φ, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.proj_apply,
      LinearMap.toSpanSingleton_apply]
    exact congrArg₂ (· + ·) (int_smul_eq_zsmul _ _ _) (int_smul_eq_zsmul _ _ _)
  have hfst : ∀ c, (integralH2Map proj₁) (φ c) = c (.inl 0) • g := fun c => by
    rw [happly, map_add, map_zsmul, map_zsmul, ← map_comp_apply, ← map_comp_apply,
      show proj₁.comp s = ContinuousMap.id Factor from rfl,
      map_id_apply, map_eq_zero_of_const _ ⟨v, fun _ => rfl⟩]
    simp only [zsmul_zero, add_zero]
  have hsnd : ∀ c, (integralH2Map proj₂) (φ c) = c (.inr 0) • g := fun c => by
    rw [happly, map_add, map_zsmul, map_zsmul, ← map_comp_apply, ← map_comp_apply,
      show proj₂.comp t = ContinuousMap.id Factor from rfl,
      map_id_apply, map_eq_zero_of_const _ ⟨v, fun _ => rfl⟩]
    simp only [zsmul_zero, zero_add]
  have hφ : Function.Bijective φ := by
    refine ⟨(injective_iff_map_eq_zero _).2 fun c h => ?_, fun x => ?_⟩
    · have h1 := congrArg (fun z => (e z).down) ((hfst c).symm.trans (by rw [h, map_zero]))
      have h2 := congrArg (fun z => (e z).down) ((hsnd c).symm.trans (by rw [h, map_zero]))
      simp [hg0] at h1 h2
      funext i
      rcases i with i | i <;> rw [Subsingleton.elim i 0]
      exacts [h1, h2]
    · obtain ⟨m, hm⟩ := hgen ((integralH2Map proj₁) x)
      obtain ⟨n, hn⟩ := hgen ((integralH2Map proj₂) x)
      exact ⟨Sum.elim (fun _ => m) (fun _ => n), bijective_proj.1
        (Prod.ext ((hfst _).trans hm.symm) ((hsnd _).trans hn.symm))⟩
  let b : Module.Basis (Fin 1 ⊕ Fin 1) ℤ (integralH2 (Factor × Factor)) :=
    Module.Basis.ofEquivFun (LinearEquiv.ofBijective φ hφ).symm
  have hs : b (.inl 0) = (integralH2Map s) g := by
    simp [b, happly]
  have ht : b (.inr 0) = (integralH2Map t) g := by
    simp [b, happly]
  have hu := (hg g).2 (Or.inl rfl)
  refine ⟨b, ?_, ?_⟩
  · rw [hs, show (univ : Set Factor) ×ˢ ({v} : Set Factor) = s '' univ by
      ext ⟨a, c⟩; simp [s, eq_comm]]
    exact hu.map s (Function.LeftInverse.isEmbedding (f := Prod.fst) (fun _ => rfl)
      continuous_fst (by fun_prop))
  · rw [ht, show ({v} : Set Factor) ×ˢ (univ : Set Factor) = t '' univ by
      ext ⟨a, c⟩; simp [t, eq_comm]]
    exact hu.map t (Function.LeftInverse.isEmbedding (f := Prod.snd) (fun _ => rfl)
      continuous_snd (by fun_prop))

/-- The second homology of `S² × S²` is not zero. -/
theorem nontrivial_homology_two : Nontrivial (integralH2 (Factor × Factor)) := by
  obtain ⟨b, -⟩ := exists_basis ⟨EuclideanSpace.single 0 1, by simp⟩
  exact nontrivial_of_ne _ _ (b.ne_zero (.inl 0))

end SphereProduct

end SingularHomology

end
