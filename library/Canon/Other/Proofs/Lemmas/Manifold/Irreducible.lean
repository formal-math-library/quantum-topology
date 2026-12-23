import Canon.Other.Proofs.Lemmas.Manifold.TopologicalManifold
import Canon.Other.Proofs.Lemmas.Manifold.TopologicalOrientability
import Canon.Other.Proofs.Lemmas.Topology.Schoenflies
import Canon.Other.Proofs.Lemmas.Topology.SphereConnectivity
import Canon.Other.Proofs.Manifold.ThreeManifold.Irreducible
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Irreducibility of space and of the 3-torus

A tame sphere in `ℝ³` bounds a ball by the generalised Schoenflies theorem. A tame sphere in a
manifold covered by `ℝ³` lifts to `ℝ³`, where the ball that it bounds is disjoint from all its
translates, provided no deck transformation carries a non-empty compact set into itself, so that it
projects to a ball. The 3-torus is an example.
-/

noncomputable section

open Set Metric Topology

namespace Canon

theorem one_lt_rank_euclideanSpace_three : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 3)) :=
  Module.one_lt_rank_of_one_lt_finrank (by simp)

/-- A bicollared sphere in three-space is the frontier of a closed ball. -/
theorem exists_ball_of_isTwoSided_sphere {S : Set (EuclideanSpace ℝ (Fin 3))}
    (g : S ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (hS : IsTwoSided S) :
    ∃ B : Set (EuclideanSpace ℝ (Fin 3)), IsCompact B ∧ frontier B = S ∧
      IsPreconnected (interior B) ∧
      IsPreconnected Bᶜ ∧ closure (interior B) = B ∧
      ∃ φ : B ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1,
        ∀ x : B, ‖(φ x).1‖ = 1 ↔ x.1 ∈ frontier B := by
  obtain ⟨c, hc, hc₀⟩ := hS
  obtain ⟨B, hBc, hfr, hB⟩ := exists_ball_of_collar one_lt_rank_euclideanSpace_three
    (hc.comp (g.symm.prodCongr (Homeomorph.refl _)).isOpenEmbedding)
  refine ⟨B, hBc, hfr.trans ?_, hB⟩
  have : (fun u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
      (c ∘ g.symm.prodCongr (Homeomorph.refl (Ioo (-1 : ℝ) 1))) (u, ⟨0, by simp⟩)) =
      Subtype.val ∘ g.symm := funext fun u => hc₀ (g.symm u)
  rw [this, range_comp, g.symm.range_coe, image_univ, Subtype.range_coe]

/-- The image of a closed ball under a map that is continuous and injective on it bounds the image
of its frontier. -/
theorem boundsBall_image {M : Type*} [TopologicalSpace M] [T2Space M]
    {B : Set (EuclideanSpace ℝ (Fin 3))}
    (φ : B ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (hφ : ∀ x : B, ‖(φ x).1‖ = 1 ↔ x.1 ∈ frontier B) {p : EuclideanSpace ℝ (Fin 3) → M}
    (hp : ContinuousOn p B)
    (hinj : InjOn p B) : BoundsBall (p '' frontier B) := by
  have : CompactSpace (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  have : CompactSpace B := φ.symm.compactSpace
  refine ⟨fun v => p (φ.symm v), ((hp.domRestrict.comp φ.symm.continuous).isClosedEmbedding
    (hinj.injective.comp φ.symm.injective)).isEmbedding, ?_⟩
  ext y
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact ⟨φ.symm v, (hφ _).1 (by rwa [φ.apply_symm_apply]), rfl⟩
  · rintro ⟨x, hx, rfl⟩
    have hB : IsClosed B := (isCompact_iff_compactSpace.2 ‹_›).isClosed
    exact ⟨φ ⟨x, hB.frontier_subset hx⟩, (hφ _).2 hx, by simp⟩

/-- Three-space is irreducible. -/
theorem isIrreducible_euclideanSpace : IsIrreducible (EuclideanSpace ℝ (Fin 3)) := by
  refine ⟨isTopologicalManifoldWithBoundary_of_manifoldInterior_eq_univ
    manifoldInterior_eq_univ_of_chartedSpace, fun S hg hS => ?_⟩
  obtain ⟨g⟩ := hg
  obtain ⟨B, -, hfr, -, -, -, φ, hφ⟩ := exists_ball_of_isTwoSided_sphere g hS
  simpa [hfr] using boundsBall_image φ hφ continuousOn_id (injOn_id B)

section Deck

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A homeomorphism that moves some linear functional by a non-zero constant carries no non-empty
compact set into itself, and neither does its inverse. -/
theorem not_mapsTo_of_shift (f : StrongDual ℝ V) {γ : V ≃ₜ V} {c : ℝ} (hc : c ≠ 0)
    (h : ∀ z, f (γ z) = f z + c) {K : Set V} (hK : IsCompact K) (hne : K.Nonempty) :
    ¬ MapsTo γ K K ∧ ¬ MapsTo γ.symm K K := by
  obtain ⟨x, hx, hmax⟩ := hK.exists_isMaxOn hne (continuous_const.mul f.continuous).continuousOn
    (f := fun z => c * f z)
  obtain ⟨x', hx', hmin⟩ := hK.exists_isMinOn hne (continuous_const.mul f.continuous).continuousOn
    (f := fun z => c * f z)
  have hpos : 0 < c * c := mul_self_pos.2 hc
  refine ⟨fun hm => ?_, fun hm => ?_⟩
  · have : c * f (γ x) ≤ c * f x := hmax (hm hx)
    rw [h, mul_add] at this
    linarith
  · have h₁ := h (γ.symm x')
    rw [γ.apply_symm_apply] at h₁
    have : c * f x' ≤ c * f (γ.symm x') := hmin (hm hx')
    rw [h₁, mul_add] at this
    linarith

/-- A translation by a non-zero vector carries no non-empty compact set into itself. -/
theorem not_mapsTo_addRight {v : V} (hv : v ≠ 0) {K : Set V} (hK : IsCompact K)
    (hne : K.Nonempty) :
    ¬ MapsTo (Homeomorph.addRight v) K K ∧ ¬ MapsTo (Homeomorph.addRight v).symm K K := by
  obtain ⟨f, -, hf⟩ := exists_dual_vector ℝ v (norm_ne_zero_iff.2 hv)
  refine not_mapsTo_of_shift f (c := ‖v‖) (norm_ne_zero_iff.2 hv) (fun z => ?_) hK hne
  simp [map_add, hf]

variable [Nontrivial V] {B : Set V} {γ : V ≃ₜ V}

/-- The frontier of a ball-like compact set is not moved into the inside by a homeomorphism whose
inverse does not carry the set into itself. -/
theorem not_subset_interior_preimage (hB : IsCompact B) (hout : IsPreconnected Bᶜ)
    (hγ : ¬ MapsTo γ.symm B B) : ¬ γ ⁻¹' frontier B ⊆ interior B := by
  intro h
  set B' := γ ⁻¹' B
  have hB' : IsCompact B' := γ.isCompact_preimage.2 hB
  have hsub : Bᶜ ⊆ interior B' ∪ B'ᶜ := fun x hx => by
    by_cases hx' : x ∈ B'
    · rw [← hB'.isClosed.closure_eq, closure_eq_interior_union_frontier,
        ← γ.preimage_frontier] at hx'
      exact Or.inl (hx'.resolve_right fun hf => hx (interior_subset (h hf)))
    · exact Or.inr hx'
  rcases hout.subset_or_subset isOpen_interior hB'.isClosed.isOpen_compl
    (disjoint_compl_right.mono_left interior_subset) hsub with h₁ | h₁
  · have : IsCompact (univ : Set V) := by
      rw [← union_compl_self B]
      exact IsCompact.of_isClosed_subset (hB.union hB') (by simp) fun x hx =>
        hx.elim Or.inl fun hx => Or.inr (interior_subset (h₁ hx))
    exact NormedSpace.unbounded_univ ℝ V this.isBounded
  · exact hγ fun x hx => compl_subset_compl.1 h₁ (show γ (γ.symm x) ∈ B by simpa using hx)

/-- A ball-like compact set whose frontier is connected and misses its image under a homeomorphism
that does not carry it into itself, in either direction, is disjoint from that image. -/
theorem apply_notMem_of_disjoint_frontier (hB : IsCompact B) (hfr : IsPreconnected (frontier B))
    (hin : IsPreconnected (interior B)) (hout : IsPreconnected Bᶜ) (hcl : closure (interior B) = B)
    (hγ : ¬ MapsTo γ B B ∧ ¬ MapsTo γ.symm B B) (hdisj : ∀ x ∈ frontier B, γ x ∉ frontier B)
    {x : V} (hx : x ∈ B) : γ x ∉ B := by
  set B' := γ ⁻¹' B
  have hB' : IsCompact B' := γ.isCompact_preimage.2 hB
  have hdecomp : ∀ y ∈ B, y ∈ interior B ∪ frontier B := fun y hy => by
    rwa [← closure_eq_interior_union_frontier, hB.isClosed.closure_eq]
  have hfr' : frontier B' = γ ⁻¹' frontier B := (γ.preimage_frontier B).symm
  have hsplit : ∀ y, y ∉ frontier B' → y ∈ interior B' ∪ B'ᶜ := fun y hy => by
    by_cases hy' : y ∈ B'
    · rw [← hB'.isClosed.closure_eq, closure_eq_interior_union_frontier] at hy'
      exact Or.inl (hy'.resolve_right hy)
    · exact Or.inr hy'
  -- the image of the frontier lies outside, and the frontier outside the image
  have h₁ : γ ⁻¹' frontier B ⊆ Bᶜ := by
    refine ((hfr.preimage_of_isClosedMap γ.injective γ.isClosedMap
      fun y _ => γ.surjective y).subset_or_subset isOpen_interior hB.isClosed.isOpen_compl
        (disjoint_compl_right.mono_left interior_subset) fun y hy => ?_).elim
      (fun h => absurd h (not_subset_interior_preimage hB hout hγ.2)) id
    by_cases hy' : y ∈ B
    · exact Or.inl ((hdecomp y hy').resolve_right fun hy'' => hdisj y hy'' hy)
    · exact Or.inr hy'
  have h₂ : frontier B ⊆ B'ᶜ := by
    refine (hfr.subset_or_subset isOpen_interior hB'.isClosed.isOpen_compl
      (disjoint_compl_right.mono_left interior_subset) fun y hy => hsplit y fun hy' => ?_).elim
      (fun h => ?_) id
    · rw [hfr'] at hy'
      exact hdisj y hy hy'
    · refine absurd (fun y hy => ?_)
        (not_subset_interior_preimage (γ := γ.symm) hB hout (by simpa using hγ.1))
      have := h hy
      rw [show interior B' = γ ⁻¹' interior B from (γ.preimage_interior B).symm] at this
      simpa using this
  intro hxv
  rcases hdecomp x hx with hxi | hxf
  · rcases hin.subset_or_subset isOpen_interior hB'.isClosed.isOpen_compl
      (disjoint_compl_right.mono_left interior_subset) (fun y hy => hsplit y fun hy' => by
        rw [hfr'] at hy'
        exact h₁ hy' (interior_subset hy)) with h | h
    · refine hγ.1 fun y hy => ?_
      have : B ⊆ B' := by
        rw [← hcl]
        exact closure_minimal (h.trans interior_subset) hB'.isClosed
      exact this hy
    · exact h hxi hxv
  · exact h₂ hxf hxv

end Deck

/-- A manifold covered by three-space is irreducible when collared spheres lift and no deck
transformation carries a non-empty compact set into itself. -/
theorem isIrreducible_of_euclidean_cover {M : Type*} [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] {p : EuclideanSpace ℝ (Fin 3) → M} (hp : IsLocalHomeomorph p)
    (hsurj : Function.Surjective p)
    (hlift : ∀ {A : Type} [TopologicalSpace A] [SimplyConnectedSpace A]
      [LocallyPathConnectedSpace A] (f : C(A, M)),
      ∃ F : C(A, EuclideanSpace ℝ (Fin 3)), p ∘ F = f)
    (hdeck : ∀ x y, p x = p y → x ≠ y →
      ∃ γ : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3),
        (∀ z, p (γ z) = p z) ∧ γ x = y ∧
        ∀ K, IsCompact K → K.Nonempty → ¬ MapsTo γ K K ∧ ¬ MapsTo γ.symm K K) :
    IsIrreducible M := by
  let _ := hp.chartedSpace (H := EuclideanSpace ℝ (Fin 3)) hsurj
  refine ⟨isTopologicalManifoldWithBoundary_of_manifoldInterior_eq_univ
    manifoldInterior_eq_univ_of_chartedSpace, fun S hg hS => ?_⟩
  obtain ⟨g⟩ := hg
  obtain ⟨c, hc, hc₀⟩ := hS
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
  have hsc : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Ioo (-1 : ℝ) 1) := by
    have := simplyConnectedSpace_sphere (E := EuclideanSpace ℝ (Fin 3)) (by simp)
    have : ContractibleSpace (Ioo (-1 : ℝ) 1) :=
      (convex_Ioo (-1) 1).contractibleSpace ⟨0, by simp⟩
    exact (((ContinuousMap.HomotopyEquiv.refl _).prodCongr
      (ContractibleSpace.hequiv_unit (Ioo (-1 : ℝ) 1)).some).trans
        (Homeomorph.prodPUnit _).toHomotopyEquiv).simplyConnectedSpace
  have : LocallyPathConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) _
  have : LocallyPathConnectedSpace (Ioo (-1 : ℝ) 1) := isOpen_Ioo.locallyPathConnectedSpace
  have hcg : IsOpenEmbedding fun q : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Ioo (-1 : ℝ) 1 =>
      c (g.symm q.1, q.2) :=
    hc.comp (g.symm.prodCongr (Homeomorph.refl _)).isOpenEmbedding
  obtain ⟨F, hF⟩ := hlift ⟨_, hcg.continuous⟩
  have hFe : IsOpenEmbedding F := hp.isOpenEmbedding_of_comp (hF ▸ hcg) F.continuous
  obtain ⟨B, hB, hfr, hin, hout, hcl, φ, hφ⟩ :=
    exists_ball_of_collar one_lt_rank_euclideanSpace_three hFe
  have hconn : IsPreconnected (frontier B) := by
    have : PreconnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := Subtype.preconnectedSpace
      (isConnected_sphere one_lt_rank_euclideanSpace_three 0 zero_le_one).isPreconnected
    rw [hfr]
    exact isPreconnected_range (F.continuous.comp (continuous_id.prodMk continuous_const))
  have himage : p '' frontier B = S := by
    have h₀ : (fun u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 => p (F (u, ⟨0, by simp⟩))) =
        Subtype.val ∘ g.symm := funext fun u => (congrFun hF _).trans (hc₀ (g.symm u))
    rw [hfr, ← range_comp, Function.comp_def, h₀, range_comp, g.symm.range_coe, image_univ,
      Subtype.range_coe]
  have hinj : InjOn p B := by
    intro x hx y hy hxy
    by_contra hne
    obtain ⟨γ, hγp, hγx, hγ⟩ := hdeck x y hxy hne
    refine apply_notMem_of_disjoint_frontier hB hconn hin hout hcl (hγ B hB ⟨x, hx⟩) ?_ hx
      (hγx.symm ▸ hy)
    intro z hz hzv
    rw [hfr] at hz hzv
    obtain ⟨u, rfl⟩ := hz
    obtain ⟨u', hu'⟩ := hzv
    have h' : ((u', ⟨0, by simp⟩) : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Ioo (-1 : ℝ) 1) =
        (u, ⟨0, by simp⟩) :=
      hcg.injective <| ((congrFun hF _).symm.trans
        ((congrArg p hu').trans (hγp _))).trans (congrFun hF _)
    obtain rfl : u' = u := congrArg Prod.fst h'
    refine (hγ _ isCompact_singleton (singleton_nonempty (F (u', ⟨0, by simp⟩)))).1 fun w hw => ?_
    rw [mem_singleton_iff] at hw ⊢
    rw [hw]
    exact hu'.symm
  rw [← himage]
  exact boundsBall_image φ hφ hp.continuous.continuousOn hinj

/-- A manifold covered by three-space with translations as deck transformations is orientable. -/
theorem isOrientableManifold_of_translation_cover {M : Type*} [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] {n : ℕ} [NeZero n] {p : EuclideanSpace ℝ (Fin n) → M}
    (hp : IsLocalHomeomorph p) (hsurj : Function.Surjective p)
    (hdeck : ∀ x y, p x = p y → ∀ z, p (z + (y - x)) = p z) : IsOrientableManifold n M := by
  let _ := hp.chartedSpace (H := EuclideanSpace ℝ (Fin n)) hsurj
  refine ⟨isTopologicalManifoldWithBoundary_of_manifoldInterior_eq_univ
    manifoldInterior_eq_univ_of_chartedSpace,
    {e | ∃ f : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) M, ⇑f = p ∧ f.symm = e},
    fun x _ => ?_, ?_⟩
  · obtain ⟨a, rfl⟩ := hsurj x
    obtain ⟨f, ha, hf⟩ := hp a
    exact ⟨f.symm, ⟨f, hf.symm, rfl⟩, by rw [hf]; exact f.map_source ha⟩
  · rintro e ⟨f, hf, rfl⟩ e' ⟨f', hf', rfl⟩ x ⟨hx, hx'⟩
    set a := f.symm x
    set b := f'.symm x
    have hab : p a = p b := by rw [← hf, f.right_inv hx, hf, ← hf', f'.right_inv hx']
    have hev : (f'.symm ∘ f.symm.symm) =ᶠ[𝓝 a] fun z => z + (b - a) := by
      have h₁ : ∀ᶠ z in 𝓝 a, z + (b - a) ∈ f'.source :=
        ((continuous_id.add continuous_const).tendsto' a b (by simp)).eventually
          (f'.open_source.mem_nhds (f'.map_target hx'))
      filter_upwards [h₁] with z hz
      rw [Function.comp_apply, f.symm_symm, hf, ← hdeck a b hab z, ← hf']
      exact f'.left_inv hz
    exact HasLocalClass.congr (hasLocalClass_add_const (b - a) a) hev.symm

/-- The universal covering of the 3-torus by three-space. -/
def threeTorusProj (x : EuclideanSpace ℝ (Fin 3)) : (Circle × Circle) × Circle :=
  ((Circle.exp (x 0), Circle.exp (x 1)), Circle.exp (x 2))

theorem continuous_threeTorusProj : Continuous threeTorusProj := by
  unfold threeTorusProj
  fun_prop

/-- A map to the 3-torus from a simply connected space lifts to three-space. -/
theorem exists_lift_threeTorusProj {A : Type*} [TopologicalSpace A] [SimplyConnectedSpace A]
    [LocallyPathConnectedSpace A] (f : C(A, (Circle × Circle) × Circle)) :
    ∃ F : C(A, EuclideanSpace ℝ (Fin 3)), threeTorusProj ∘ F = f := by
  obtain ⟨a⟩ : Nonempty A := PathConnectedSpace.nonempty
  have key : ∀ h : C(A, Circle), ∃ H : C(A, ℝ), Circle.exp ∘ H = h := fun h => by
    obtain ⟨t, ht⟩ := Circle.exp_surjective (h a)
    exact (Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts h a t ht).exists.imp
      fun _ hH => hH.2
  obtain ⟨H₀, h₀⟩ := key ⟨fun b => (f b).1.1, by fun_prop⟩
  obtain ⟨H₁, h₁⟩ := key ⟨fun b => (f b).1.2, by fun_prop⟩
  obtain ⟨H₂, h₂⟩ := key ⟨fun b => (f b).2, by fun_prop⟩
  exact ⟨⟨fun b => WithLp.toLp 2 ![H₀ b, H₁ b, H₂ b], by fun_prop⟩, funext fun b =>
    Prod.ext (Prod.ext (congrFun h₀ b) (congrFun h₁ b)) (congrFun h₂ b)⟩

/-- A product of local homeomorphisms is a local homeomorphism. -/
theorem isLocalHomeomorph_prodMap {X Y X' Y' : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace X'] [TopologicalSpace Y'] {f : X → Y} {f' : X' → Y'}
    (hf : IsLocalHomeomorph f) (hf' : IsLocalHomeomorph f') :
    IsLocalHomeomorph (Prod.map f f') := fun x => by
  obtain ⟨e, he, rfl⟩ := hf x.1
  obtain ⟨e', he', rfl⟩ := hf' x.2
  exact ⟨e.prod e', ⟨he, he'⟩, rfl⟩

theorem exp_add_sub {a b : ℝ} (h : Circle.exp a = Circle.exp b) (c : ℝ) :
    Circle.exp (c + (b - a)) = Circle.exp c := by
  rw [Circle.exp_add, Circle.exp_sub, h, div_self', mul_one]

theorem threeTorusProj_add_sub {x y : EuclideanSpace ℝ (Fin 3)}
    (h : threeTorusProj x = threeTorusProj y) (z : EuclideanSpace ℝ (Fin 3)) :
    threeTorusProj (z + (y - x)) = threeTorusProj z := by
  obtain ⟨⟨h₀, h₁⟩, h₂⟩ := And.imp_left Prod.ext_iff.1 (Prod.ext_iff.1 h)
  simp only [threeTorusProj, PiLp.add_apply, PiLp.sub_apply]
  exact Prod.ext (Prod.ext (exp_add_sub h₀ _) (exp_add_sub h₁ _)) (exp_add_sub h₂ _)

theorem isLocalHomeomorph_threeTorusProj : IsLocalHomeomorph threeTorusProj := by
  let e : EuclideanSpace ℝ (Fin 3) ≃ₜ (ℝ × ℝ) × ℝ :=
    { toFun := fun x => ((x 0, x 1), x 2)
      invFun := fun q => WithLp.toLp 2 ![q.1.1, q.1.2, q.2]
      left_inv := fun x => by ext i; fin_cases i <;> simp
      right_inv := fun q => by simp
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hexp := Circle.isCoveringMap_exp.isLocalHomeomorph
  exact (isLocalHomeomorph_prodMap (isLocalHomeomorph_prodMap hexp hexp) hexp).comp
    e.isLocalHomeomorph

theorem surjective_threeTorusProj : Function.Surjective threeTorusProj := fun y => by
  obtain ⟨⟨a, b⟩, c⟩ := y
  obtain ⟨s, rfl⟩ := Circle.exp_surjective a
  obtain ⟨t, rfl⟩ := Circle.exp_surjective b
  obtain ⟨u, rfl⟩ := Circle.exp_surjective c
  exact ⟨WithLp.toLp 2 ![s, t, u], by simp [threeTorusProj]⟩

/-- The 3-torus is irreducible. -/
theorem isIrreducible_threeTorus : IsIrreducible ((Circle × Circle) × Circle) :=
  isIrreducible_of_euclidean_cover isLocalHomeomorph_threeTorusProj surjective_threeTorusProj
    (fun f => exists_lift_threeTorusProj f) fun x y hxy hne =>
    ⟨Homeomorph.addRight (y - x), threeTorusProj_add_sub hxy, by simp,
      fun _ hK hK' => not_mapsTo_addRight (sub_ne_zero.2 (Ne.symm hne)) hK hK'⟩

end Canon

end
