/-
The product of a circle and a sphere is prime.
-/
import Canon.Lemmas.Covering.ProdMap
import Canon.Lemmas.Manifold3.IrreducibleCovering
import Canon.Lemmas.Manifold3.IrreduciblePrime
import Canon.Lemmas.Manifold3.RoundSphere
import Canon.Lemmas.Manifold3.SeparatingSphere
import Canon.TopManifold.PrimeDecomposition

/-!
# The product of a circle and a sphere is prime

The product `S¹ × S²` is covered by punctured space, the deck transformations being the dilations
by the powers of `exp (2π)`.  A lifted sphere bounds a ball in space.  If the ball misses the origin
it descends to the product; if it contains the origin, the sphere does not separate the product.

## Main results

* `Manifold3.smul_notMem_range_of_isEmbedding`: a dilation moving the boundary sphere of a ball
  away from the origin off itself moves the ball off itself.
* `Manifold3.exists_ball_of_separating_circle_prod_sphere`: a bicollared sphere which separates
  `S¹ × S²` bounds a ball in it.
* `TopManifold.isPrime_of_forall_separating`: a manifold in which separating spheres bound balls
  is prime.
* `TopManifold.isPrime_of_homeomorph_circle_prod_sphere`: `S¹ × S²` is prime, with every
  orientation.
-/

open Topology Metric Set Filter

universe u

namespace Manifold3

section Dilation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A dilation by a factor greater than one maps no bounded set with a point other than the origin
into itself. -/
theorem not_mapsTo_smul_of_one_lt {D : Set E} (hb : Bornology.IsBounded D) {x : E} (hx : x ∈ D)
    (hx0 : x ≠ 0) {r : ℝ} (hr : 1 < r) : ¬ MapsTo (r • ·) D D := fun h => by
  obtain ⟨C, hC⟩ := hb.exists_norm_le
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (C / ‖x‖) hr
  have hmem : ∀ n : ℕ, r ^ n • x ∈ D := fun n => by
    induction n with
    | zero => simpa using hx
    | succ n ih => rw [pow_succ', mul_smul]; exact h ih
  have h1 := hC _ (hmem n)
  rw [norm_smul, Real.norm_of_nonneg (pow_nonneg (by linarith) n)] at h1
  rw [div_lt_iff₀ (norm_pos_iff.2 hx0)] at hn
  linarith

/-- A dilation other than the identity maps no nonempty bounded set away from the origin into
itself. -/
theorem not_mapsTo_smul {D : Set E} (hb : Bornology.IsBounded D) (h0 : (0 : E) ∉ closure D)
    (hne : D.Nonempty) {r : ℝ} (hr : 0 < r) (hr1 : r ≠ 1) : ¬ MapsTo (r • ·) D D := by
  obtain ⟨x, hx⟩ := hne
  rcases hr1.lt_or_gt with hlt | hgt
  · intro h
    have hmem : ∀ n : ℕ, r ^ n • x ∈ D := fun n => by
      induction n with
      | zero => simpa using hx
      | succ n ih => rw [pow_succ', mul_smul]; exact h ih
    refine h0 (mem_closure_of_tendsto ?_ (Eventually.of_forall hmem : ∀ᶠ n in atTop, _))
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr.le hlt).smul_const x
  · exact not_mapsTo_smul_of_one_lt hb hx
      (fun h => h0 (h ▸ subset_closure hx)) hgt

variable {f : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 → E}

omit [NormedSpace ℝ E] in
/-- The closure of the image of the open ball is the image of the closed ball. -/
theorem closure_image_lt (hf : Continuous f) :
    closure (f '' {x | ‖(x : EuclideanSpace ℝ (Fin 3))‖ < 1}) = range f := by
  have : CompactSpace (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  exact (closure_minimal (image_subset_range _ _) (isCompact_range hf).isClosed).antisymm
    (range_subset_closure_image hf)

/-- Let `f` embed the closed unit ball in a real normed space, away from the origin, with open
image of the open ball.  A dilation that moves the boundary sphere off itself moves the whole
ball off itself. -/
theorem smul_notMem_range_of_isEmbedding [Nontrivial E] (hf : IsEmbedding f)
    (hfo : IsOpen (f '' {x | ‖(x : EuclideanSpace ℝ (Fin 3))‖ < 1})) (h0 : (0 : E) ∉ range f)
    {r : ℝ} (hr : 0 < r) (hr1 : r ≠ 1)
    (hS : ∀ x ∈ f '' {x | ‖(x : EuclideanSpace ℝ (Fin 3))‖ = 1},
      r • x ∉ f '' {x | ‖(x : EuclideanSpace ℝ (Fin 3))‖ = 1}) :
    ∀ x ∈ range f, r • x ∉ range f := by
  have : CompactSpace (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  set D := f '' {x | ‖(x : EuclideanSpace ℝ (Fin 3))‖ < 1} with hD
  set S := f '' {x | ‖(x : EuclideanSpace ℝ (Fin 3))‖ = 1} with hSdef
  have hcl : closure D = range f := closure_image_lt hf.continuous
  have hunion : range f = D ∪ S := range_eq_image_union_image f
  let τ : E ≃ₜ E := Homeomorph.smulOfNeZero r hr.ne'
  have hτ : ∀ x, τ x = r • x := fun x => rfl
  have hcl' : closure (τ '' D) = τ '' D ∪ τ '' S := by
    rw [← τ.image_closure, hcl, hunion, image_union]
  have hSS : Disjoint S (τ '' S) := by
    rw [Set.disjoint_left]
    rintro x hx ⟨y, hy, rfl⟩
    exact hS y hy hx
  have hb : Bornology.IsBounded D :=
    (isCompact_range hf.continuous).isBounded.subset (image_subset_range _ _)
  have hb' : Bornology.IsBounded (τ '' D) :=
    ((isCompact_range hf.continuous).image τ.continuous).isBounded.subset
      (image_mono (image_subset_range _ _))
  have hne : D.Nonempty := ⟨f ⟨0, by simp⟩, ⟨0, by simp⟩, by simp, rfl⟩
  have huniv : D ∪ τ '' D ≠ univ := fun h =>
    NormedSpace.unbounded_univ ℝ E (h ▸ hb.union hb')
  have h0D : (0 : E) ∉ closure D := hcl ▸ h0
  have hdisj : Disjoint D (τ '' D) := by
    rcases subset_or_subset_or_disjoint_of_closure_subset hfo (τ.isOpenMap _ hfo)
      (isPreconnected_image_lt hf.continuous)
      ((isPreconnected_image_lt hf.continuous).image τ τ.continuous.continuousOn)
      (isPreconnected_image_eq hf.continuous)
      ((isPreconnected_image_eq hf.continuous).image τ τ.continuous.continuousOn)
      (hcl.trans hunion).le hcl'.le hSS hne huniv with h | h | h
    · refine absurd (fun x hx => ?_)
        (not_mapsTo_smul hb h0D hne (inv_pos.2 hr) (inv_ne_one.2 hr1))
      obtain ⟨y, hy, rfl⟩ := h hx
      simpa [hτ, smul_smul, inv_mul_cancel₀ hr.ne'] using hy
    · exact absurd (fun x hx => h ⟨x, hx, rfl⟩) (not_mapsTo_smul hb h0D hne hr hr1)
    · exact h
  intro x hx hrx
  rw [hunion] at hx hrx
  rcases hx with hx | hx <;> rcases hrx with hrx | hrx
  · exact Set.disjoint_left.1 hdisj hrx ⟨x, hx, rfl⟩
  · obtain ⟨z, hz, hz'⟩ := mem_closure_iff.1 ((hcl.trans hunion).ge (Or.inr hrx)) _
      (τ.isOpenMap _ hfo) ⟨x, hx, rfl⟩
    exact Set.disjoint_left.1 hdisj hz' hz
  · obtain ⟨z, hz, hz'⟩ := mem_closure_iff.1
      (hcl'.ge (Or.inr ⟨x, hx, rfl⟩) : τ x ∈ closure (τ '' D)) _ hfo hrx
    exact Set.disjoint_left.1 hdisj hz hz'
  · exact hS x hx hrx

end Dilation

/-- A bicollared sphere of `S¹ × S²` whose two sides lie in disjoint open sets, which with the
sphere fill the product, bounds a ball. -/
theorem exists_ball_of_separating_circle_prod_sphere
    {c : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ →
      Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hc : IsOpenEmbedding c) {U₁ U₂ : Set (Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)}
    (h₁ : IsOpen U₁) (h₂ : IsOpen U₂) (hd : Disjoint U₁ U₂)
    (hcover : ∀ w, w ∈ U₁ ∪ U₂ ∨ w ∈ range fun u => c (u, 0))
    (hpos : ∀ u t, 0 < t → c (u, t) ∈ U₁) (hneg : ∀ u t, t < 0 → c (u, t) ∈ U₂) :
    ∃ f : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 →
        Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, IsEmbedding f ∧
      IsOpen (f '' {x | ‖(x : EuclideanSpace ℝ (Fin 3))‖ < 1}) ∧
        f '' {x | ‖(x : EuclideanSpace ℝ (Fin 3))‖ = 1} = range fun u => c (u, 0) := by
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    simp [← Module.finrank_eq_rank]
  have : CompactSpace (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  have hsc := simplyConnectedSpace_sphere_prod_real
  have hlpc := locallyPathConnectedSpace_sphere_prod_real
  -- the covering by punctured space
  obtain ⟨ι₀, hι₀, hι₀exp, hι₀r⟩ :=
    RoundSphere.exists_isOpenEmbedding_radial (EuclideanSpace ℝ (Fin 3))
  let ι : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3) :=
    fun z => ι₀ (z.2, z.1)
  have hι : IsOpenEmbedding ι := hι₀.comp (Homeomorph.prodComm _ _).isOpenEmbedding
  have hιr : ∀ x, x ≠ 0 → ∃ z, ι z = x := fun x hx => by
    obtain ⟨⟨v, t⟩, h⟩ := hι₀r.ge (show x ∈ ({0}ᶜ : Set _) from hx)
    exact ⟨(t, v), h⟩
  have hι0 : ∀ z, ι z ≠ 0 := fun z h =>
    (hι₀r.le (mem_range_self (z.2, z.1)) : ι z ∈ ({0}ᶜ : Set _)) h
  let k : ℤ → ℝ := fun m => Real.exp (m * (2 * Real.pi))
  have hk : ∀ m n : ℤ, k (m + n) = k m * k n := fun m n => by
    simp only [k, Int.cast_add, add_mul, Real.exp_add]
  have hk0 : k 0 = 1 := by simp [k]
  have hksmul : ∀ (m n : ℤ) (x : EuclideanSpace ℝ (Fin 3)), k m • k n • x = k (m + n) • x :=
    fun m n x => by rw [hk, mul_smul]
  let p : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 →
      Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := Prod.map Circle.exp id
  have cov : IsCoveringMap p := Circle.isCoveringMap_exp.prodMap IsCoveringMap.id
  have hshift : ∀ z z', p z = p z' → ∃ m : ℤ, ι z = k m • ι z' := by
    intro z z' h
    obtain ⟨he, hv⟩ := Prod.ext_iff.1 h
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 he
    refine ⟨m, ?_⟩
    change z.2 = z'.2 at hv
    simp only [ι, hι₀exp, hv, hm, k, Real.exp_add, smul_smul, mul_comm (Real.exp z'.1)]
  have hshift' : ∀ (m : ℤ) z, ∃ z', p z' = p z ∧ ι z' = k m • ι z := fun m z => by
    refine ⟨(z.1 + m * (2 * Real.pi), z.2), Prod.ext ?_ rfl, ?_⟩
    · exact Circle.exp_eq_exp.2 ⟨m, rfl⟩
    · simp only [ι, hι₀exp, k, Real.exp_add, smul_smul, mul_comm (Real.exp z.1)]
  -- the lifted sphere and its ball
  let u₀ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  obtain ⟨z₀, hz₀⟩ : ∃ z, p z = c (u₀, 0) := by
    obtain ⟨t, ht⟩ : ∃ t, Circle.exp t = (c (u₀, 0)).1 := ⟨_, Circle.exp_arg _⟩
    exact ⟨(t, (c (u₀, 0)).2), Prod.ext ht rfl⟩
  obtain ⟨c', ⟨-, hc'⟩, -⟩ :=
    cov.existsUnique_continuousMap_lifts ⟨c, hc.continuous⟩ (u₀, 0) z₀ hz₀
  have hc'p : ∀ a, p (c' a) = c a := fun a => congrFun hc' a
  have hc'o : IsOpenEmbedding c' := cov.isLocalHomeomorph.isOpenEmbedding_of_comp
    (show IsOpenEmbedding (p ∘ c') by rw [show p ∘ c' = c from hc']; exact hc) c'.continuous
  let g := fun a => ι (c' a)
  have hg : IsOpenEmbedding g := hι.comp hc'o
  obtain ⟨f, hf, hfo, hfS⟩ := Schoenflies.exists_ball_of_bicollar hrank hg
  set D := f '' {x | ‖(x : EuclideanSpace ℝ (Fin 3))‖ < 1} with hDdef
  have hcl : closure D = range f := closure_image_lt hf.continuous
  have hunion : range f = D ∪ range fun u => g (u, 0) :=
    (range_eq_image_union_image f).trans (by rw [hfS])
  have hDS : ∀ u, g (u, 0) ∉ D := by
    rintro u ⟨x, hx, hxu⟩
    obtain ⟨y, hy, hyu⟩ := hfS.ge ⟨u, rfl⟩
    have h : ‖(x : EuclideanSpace ℝ (Fin 3))‖ < 1 := hx
    rw [hf.injective (hxu.trans hyu.symm)] at h
    exact h.ne hy
  have hmS : ∀ m : ℤ, m ≠ 0 → ∀ u v, k m • g (u, 0) ≠ g (v, 0) := by
    intro m hm u v h
    obtain ⟨z', hz', hz''⟩ := hshift' m (c' (u, 0))
    have hzv : z' = c' (v, 0) := hι.injective (hz''.trans h)
    have hcuv : c (u, 0) = c (v, 0) := by rw [← hc'p (u, 0), ← hc'p (v, 0), ← hzv, hz']
    have huv : u = v := (Prod.ext_iff.1 (hc.injective hcuv)).1
    have h1 : (k m - 1) • g (v, 0) = 0 := by
      rw [sub_smul, one_smul, sub_eq_zero]
      exact huv ▸ h
    have hkm : k m = 1 := sub_eq_zero.1 ((smul_eq_zero.1 h1).resolve_right (hι0 _))
    simp [k, hm, Real.pi_ne_zero] at hkm
  by_cases h0 : (0 : EuclideanSpace ℝ (Fin 3)) ∉ range f
  · -- the ball descends
    choose f' hf' using fun x => hιr (f x) fun h => h0 ⟨x, h⟩
    have hf'c : Continuous f' := hι.isEmbedding.continuous_iff.2
      (show Continuous (ι ∘ f') by rw [show ι ∘ f' = f from funext hf']; exact hf.continuous)
    have himage : ∀ s, f' '' s = ι ⁻¹' (f '' s) := fun s => by
      rw [show f = ι ∘ f' from (funext hf').symm, image_comp, preimage_image_eq _ hι.injective]
    have hinj : Function.Injective (p ∘ f') := by
      intro x y hxy
      obtain ⟨m, hm⟩ := hshift _ _ hxy
      rw [hf', hf'] at hm
      by_cases hm0 : m = 0
      · rw [hm0, hk0, one_smul] at hm
        exact hf.injective hm
      · have hkm : k m ≠ 1 := by simp [k, hm0, Real.pi_ne_zero]
        refine absurd (⟨x, hm⟩ : k m • f y ∈ range f) (smul_notMem_range_of_isEmbedding hf hfo h0
          (Real.exp_pos _) hkm ?_ _ (mem_range_self y))
        rw [hfS]
        rintro _ ⟨u, rfl⟩ ⟨v, hv⟩
        exact hmS m hm0 u v hv.symm
    refine ⟨p ∘ f', (Continuous.isClosedEmbedding (cov.continuous.comp hf'c) hinj).isEmbedding,
      ?_, ?_⟩
    · rw [image_comp, himage]
      exact cov.isLocalHomeomorph.isOpenMap _ (hfo.preimage hι.continuous)
    · rw [image_comp, himage, hfS]
      ext w
      constructor
      · rintro ⟨z, ⟨u, hu⟩, rfl⟩
        exact ⟨u, by rw [← hι.injective hu, hc'p]⟩
      · rintro ⟨u, rfl⟩
        exact ⟨c' (u, 0), ⟨u, rfl⟩, hc'p _⟩
  -- a ball around the origin: the sphere does not separate
  exfalso
  rw [not_not] at h0
  have h0D : (0 : EuclideanSpace ℝ (Fin 3)) ∈ D := by
    rcases hunion.le h0 with h | ⟨u, hu⟩
    · exact h
    · exact absurd hu (hι0 _)
  have hclopen : ∀ G : Set (EuclideanSpace ℝ (Fin 3)), Bornology.IsBounded G → 0 ∈ G →
      IsOpen G → IsClosed G → False := fun G hb h ho hc' => by
    rcases isClopen_iff.1 ⟨hc', ho⟩ with h' | h'
    · exact (Set.ext_iff.1 h' 0).1 h
    · exact NormedSpace.unbounded_univ ℝ (EuclideanSpace ℝ (Fin 3)) (h' ▸ hb)
  have hbf : Bornology.IsBounded (range f) := (isCompact_range hf.continuous).isBounded
  -- each half of the collar is inside or outside
  have hhalf : ∀ I : Set ℝ, IsPreconnected I → (0 : ℝ) ∉ I →
      (∀ u, ∀ t ∈ I, g (u, t) ∈ D) ∨ (∀ u, ∀ t ∈ I, g (u, t) ∉ range f) := by
    intro I hI hI0
    have hS2 : IsPreconnected (univ : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :=
      (Subtype.preconnectedSpace (isPreconnected_sphere hrank 0 1)).isPreconnected_univ
    have hsub : g '' (univ ×ˢ I) ⊆ D ∪ (range f)ᶜ := by
      rintro _ ⟨⟨u, t⟩, ⟨-, ht⟩, rfl⟩
      by_cases h : g (u, t) ∈ range f
      · rcases hunion.le h with h' | ⟨v, hv⟩
        · exact Or.inl h'
        · have h0t : (0 : ℝ) = t := (Prod.ext_iff.1 (hg.injective hv)).2
          exact absurd (h0t ▸ ht) hI0
      · exact Or.inr h
    rcases ((hS2.prod hI).image g hg.continuous.continuousOn).subset_or_subset hfo
      (isCompact_range hf.continuous).isClosed.isOpen_compl
      (Set.disjoint_left.2 fun x hx hx' => hx' (image_subset_range _ _ hx)) hsub with h | h
    · exact Or.inl fun u t ht => h ⟨(u, t), ⟨trivial, ht⟩, rfl⟩
    · exact Or.inr fun u t ht => h ⟨(u, t), ⟨trivial, ht⟩, rfl⟩
  obtain ⟨Ui, Uo, hUi, hUo, hdio, hcov, hin, hout⟩ : ∃ Ui Uo, IsOpen Ui ∧ IsOpen Uo ∧
      Disjoint Ui Uo ∧ (∀ w, w ∈ Ui ∪ Uo ∨ w ∈ range fun u => c (u, 0)) ∧
      (∀ q, g q ∈ D → c q ∈ Ui) ∧ ∀ q, g q ∉ range f → c q ∈ Uo := by
    have h0f : ∀ u, g (u, 0) ∈ range f := fun u => hunion.ge (Or.inr ⟨u, rfl⟩)
    rcases hhalf (Ioi 0) isPreconnected_Ioi self_notMem_Ioi with hp | hp <;>
      rcases hhalf (Iio 0) isPreconnected_Iio self_notMem_Iio with hn | hn
    · refine (hclopen (range f) hbf h0 ?_ (isCompact_range hf.continuous).isClosed).elim
      refine isOpen_iff_forall_mem_open.2 fun x hx => ?_
      rcases hunion.le hx with h | ⟨u, rfl⟩
      · exact ⟨D, image_subset_range _ _, hfo, h⟩
      · refine ⟨range g, ?_, hg.isOpen_range, mem_range_self _⟩
        rintro _ ⟨⟨v, t⟩, rfl⟩
        rcases lt_trichotomy t 0 with ht | rfl | ht
        exacts [image_subset_range _ _ (hn v t ht), h0f v, image_subset_range _ _ (hp v t ht)]
    · refine ⟨U₁, U₂, h₁, h₂, hd, hcover, ?_, ?_⟩ <;> rintro ⟨u, t⟩ hq <;>
        rcases lt_trichotomy t 0 with ht | rfl | ht
      exacts [absurd (image_subset_range _ _ hq) (hn u t ht), absurd hq (hDS u), hpos u t ht,
        hneg u t ht, absurd (h0f u) hq, absurd (image_subset_range _ _ (hp u t ht)) hq]
    · refine ⟨U₂, U₁, h₂, h₁, hd.symm, fun w => union_comm U₁ U₂ ▸ hcover w, ?_, ?_⟩ <;>
        rintro ⟨u, t⟩ hq <;> rcases lt_trichotomy t 0 with ht | rfl | ht
      exacts [hneg u t ht, absurd hq (hDS u), absurd (image_subset_range _ _ hq) (hp u t ht),
        absurd (image_subset_range _ _ (hn u t ht)) hq, absurd (h0f u) hq, hpos u t ht]
    · obtain ⟨x, hx, hxD⟩ := mem_closure_iff.1 (hcl.ge (h0f u₀)) _ hg.isOpen_range
        (mem_range_self _)
      obtain ⟨⟨u, t⟩, rfl⟩ := hx
      rcases lt_trichotomy t 0 with ht | rfl | ht
      · exact absurd (image_subset_range _ _ hxD) (hn u t ht)
      · exact absurd hxD (hDS u)
      · exact absurd (image_subset_range _ _ hxD) (hp u t ht)
  -- the translate of the ball by `exp (2π)`
  let τ : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3) :=
    Homeomorph.smulOfNeZero (k 1) (Real.exp_pos _).ne'
  have hτ : ∀ x, τ x = k 1 • x := fun x => rfl
  have hcl' : closure (τ '' D) = τ '' D ∪ τ '' range fun u => g (u, 0) := by
    rw [← τ.image_closure, hcl, hunion, image_union]
  have hbD : Bornology.IsBounded D := hbf.subset (image_subset_range _ _)
  have hbτ : Bornology.IsBounded (τ '' range f) :=
    ((isCompact_range hf.continuous).image τ.continuous).isBounded
  have hbτD : Bornology.IsBounded (τ '' D) := hbτ.subset (image_mono (image_subset_range _ _))
  have hk1 : 1 < k 1 := by
    have := Real.pi_pos
    simp only [k, Int.cast_one, one_mul, Real.one_lt_exp_iff]
    positivity
  have hτ0 : (0 : EuclideanSpace ℝ (Fin 3)) ∈ τ '' D := ⟨0, h0D, by simp [hτ]⟩
  have hpre : IsPreconnected (range fun u => g (u, 0)) :=
    hfS ▸ isPreconnected_image_eq hf.continuous
  have hDτ : D ⊆ τ '' D := by
    rcases subset_or_subset_or_disjoint_of_closure_subset hfo (τ.isOpenMap _ hfo)
      (isPreconnected_image_lt hf.continuous)
      ((isPreconnected_image_lt hf.continuous).image τ τ.continuous.continuousOn) hpre
      (hpre.image τ τ.continuous.continuousOn) (hcl.trans hunion).le hcl'.le
      (Set.disjoint_left.2 fun x hx hx' => by
        obtain ⟨v, rfl⟩ := hx
        obtain ⟨_, ⟨u, rfl⟩, h⟩ := hx'
        exact hmS 1 one_ne_zero u v h)
      ⟨0, h0D⟩ (fun h => NormedSpace.unbounded_univ ℝ (EuclideanSpace ℝ (Fin 3))
        (h ▸ hbD.union hbτD)) with h | h | h
    · exact h
    · obtain ⟨ε, hε, hεD⟩ := Metric.isOpen_iff.1 hfo 0 h0D
      refine absurd (fun x hx => h ⟨x, hx, rfl⟩) (not_mapsTo_smul_of_one_lt hbD
        (x := EuclideanSpace.single 0 (ε / 2)) (hεD ?_) (by simp [hε.ne']) hk1)
      simp [abs_of_pos hε, hε]
    · exact absurd hτ0 (Set.disjoint_left.1 h h0D)
  have hSτ : ∀ u, g (u, 0) ∈ τ '' D := fun u => by
    rcases hcl'.le (closure_mono hDτ (hcl.ge (hunion.ge (Or.inr ⟨u, rfl⟩)))) with
      h | ⟨_, ⟨v, rfl⟩, hv⟩
    · exact h
    · exact absurd hv (hmS 1 one_ne_zero v u)
  have hfτ : range f ⊆ τ '' D := by
    rw [hunion]
    exact union_subset hDτ (range_subset_iff.2 hSτ)
  have hdown : ∀ n : ℕ, ∀ y ∈ D, k (-n) • y ∈ D := by
    intro n
    induction n with
    | zero => intro y hy; simpa [hk0] using hy
    | succ n ih =>
      intro y hy
      obtain ⟨y', hy', rfl⟩ := hDτ hy
      rw [hτ, hksmul, show -((n + 1 : ℕ) : ℤ) + 1 = -(n : ℤ) by push_cast; ring]
      exact ih y' hy'
  -- no other lift of the sphere lies in the shell
  have hlift : ∀ (m : ℤ) u, k m • g (u, 0) ∈ τ '' D → k m • g (u, 0) ∈ range f := by
    intro m u hm
    rcases lt_trichotomy m 0 with hlt | rfl | hgt
    · obtain ⟨y, hy, hyu⟩ := hSτ u
      obtain ⟨n, hn⟩ : ∃ n : ℕ, m + 1 = -(n : ℤ) := ⟨(-(m + 1)).toNat, by omega⟩
      rw [← hyu, hτ, hksmul, hn]
      exact image_subset_range _ _ (hdown n y hy)
    · rw [hk0, one_smul]
      exact hunion.ge (Or.inr ⟨u, rfl⟩)
    · obtain ⟨y, hy, hyu⟩ := hm
      obtain ⟨n, hn⟩ : ∃ n : ℕ, m = (n : ℤ) + 1 := ⟨(m - 1).toNat, by omega⟩
      refine absurd (?_ : g (u, 0) ∈ D) (hDS u)
      have h1 : k (-m) • τ y = g (u, 0) := by
        rw [hyu, hksmul, neg_add_cancel, hk0, one_smul]
      rw [← h1, hτ, hksmul, show -m + 1 = -(n : ℤ) by omega]
      exact hdown n y hy
  set W := {x ∈ τ '' D | x ∉ range f ∧ x ∈ ι '' (p ⁻¹' Uo)} with hWdef
  have hWo : IsOpen W := (τ.isOpenMap _ hfo).inter
    ((isCompact_range hf.continuous).isClosed.isOpen_compl.inter
      (hι.isOpenMap _ (hUo.preimage cov.continuous)))
  refine hclopen (range f ∪ W) (hbf.union (hbτD.subset fun x hx => hx.1)) (Or.inl h0) ?_ ?_
  · refine isOpen_iff_forall_mem_open.2 fun x hx => ?_
    rcases hx with hx | hx
    · rcases hunion.le hx with h | ⟨u, rfl⟩
      · exact ⟨D, fun y hy => Or.inl (image_subset_range _ _ hy), hfo, h⟩
      · refine ⟨range g ∩ τ '' D, ?_, hg.isOpen_range.inter (τ.isOpenMap _ hfo),
          mem_range_self _, hSτ u⟩
        rintro _ ⟨⟨q, rfl⟩, hq⟩
        by_cases h : g q ∈ range f
        · exact Or.inl h
        · exact Or.inr ⟨hq, h, c' q, by rw [mem_preimage, hc'p]; exact hout q h, rfl⟩
    · exact ⟨W, subset_union_right, hWo, hx⟩
  · refine isClosed_of_closure_subset fun x hx => ?_
    rw [closure_union, (isCompact_range hf.continuous).isClosed.closure_eq] at hx
    refine hx.elim Or.inl fun hx => ?_
    by_cases hxf : x ∈ range f
    · exact Or.inl hxf
    rcases hcl'.le (closure_mono (fun y (hy : y ∈ W) => hy.1) hx) with hxD | ⟨_, ⟨u, rfl⟩, hux⟩
    · obtain ⟨z, rfl⟩ := hιr x fun h => hxf (h ▸ h0)
      rcases hcov (p z) with (hzi | hzo) | ⟨u, hu⟩
      · obtain ⟨y, ⟨z', hz', rfl⟩, -, -, z'', hz'', he⟩ := mem_closure_iff.1 hx _
          (hι.isOpenMap _ (hUi.preimage cov.continuous)) ⟨z, hzi, rfl⟩
        rw [hι.injective he] at hz''
        exact absurd hz'' (Set.disjoint_left.1 hdio hz')
      · exact Or.inr ⟨hxD, hxf, z, hzo, rfl⟩
      · obtain ⟨m, hm⟩ := hshift z (c' (u, 0)) (hu.symm.trans (hc'p _).symm)
        exact absurd (hm ▸ hlift m u (hm ▸ hxD)) hxf
    · obtain ⟨y, ⟨_, ⟨q, rfl⟩, rfl⟩, ⟨y', hy', hyy⟩, -, z, hz, hzy⟩ := mem_closure_iff.1 hx _
        (τ.isOpenMap _ hg.isOpen_range) ⟨g (u, 0), mem_range_self _, hux⟩
      have hqi := hin q (τ.injective hyy ▸ hy')
      obtain ⟨z', hz', hz''⟩ := hshift' 1 (c' q)
      have hzz : z = z' := hι.injective (hzy.trans hz''.symm)
      rw [mem_preimage, hzz, hz', hc'p] at hz
      exact absurd hz (Set.disjoint_left.1 hdio hqi)

/-- A bicollared sphere of `S¹ × S²` with disconnected complement bounds a ball. -/
theorem exists_ball_circle_prod_sphere_of_not_isPreconnected
    {c : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ →
      Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hc : IsOpenEmbedding c) (hsep : ¬ IsPreconnected (range fun u => c (u, 0))ᶜ) :
    ∃ f : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 →
        Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, IsEmbedding f ∧
      IsOpen (f '' {x | ‖(x : EuclideanSpace ℝ (Fin 3))‖ < 1}) ∧
        f '' {x | ‖(x : EuclideanSpace ℝ (Fin 3))‖ = 1} = range fun u => c (u, 0) := by
  have : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    Subtype.connectedSpace (isConnected_sphere (by simp [← Module.finrank_eq_rank]) 0 zero_le_one)
  obtain ⟨U, V, hU, hV, hd, hu, hpos, hneg⟩ := exists_open_sides hc hsep
  refine exists_ball_of_separating_circle_prod_sphere hc hU hV hd (fun w => ?_) hpos hneg
  by_cases hw : w ∈ range fun u => c (u, 0)
  · exact Or.inr hw
  · exact Or.inl (hu.ge hw)

end Manifold3

namespace TopManifold

open Function

/-- A connected oriented 3-manifold in which every separating bicollared sphere bounds a ball is
prime: the sphere of a sum separates, so it bounds a ball, and a summand is a sphere. -/
theorem isPrime_of_forall_separating {P : OrientedManifold.{u} 3} [ConnectedSpace P.carrier]
    (h : ∀ c : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → P.carrier, IsOpenEmbedding c →
      ¬ IsPreconnected (range fun v => c (v, 0))ᶜ →
        ∃ f : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 → P.carrier, IsEmbedding f ∧
          IsOpen (f '' {x | ‖(x : EuclideanSpace ℝ (Fin 3))‖ < 1}) ∧
            f '' {x | ‖(x : EuclideanSpace ℝ (Fin 3))‖ = 1} = range fun v => c (v, 0)) :
    IsPrime P := by
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    simp [← Module.finrank_eq_rank]
  refine ⟨‹_›, ?_⟩
  rintro A B hA hB ⟨i₁, i₂, j₁, j₂, h1, h2, h3, h4, -, -, h7, h8, h9⟩
  have := A.isTopologicalManifold.2.1
  have := B.isTopologicalManifold.2.1
  have := P.isTopologicalManifold.2.1
  have hl₁ : IsLocalHomeomorphOn j₁ {i₁ 0}ᶜ :=
    (isLocalHomeomorphOn_iff_isOpenEmbedding_restrict _).2
      fun _ hx => ⟨_, isOpen_compl_singleton.mem_nhds hx, h3⟩
  have hl₂ : IsLocalHomeomorphOn j₂ {i₂ 0}ᶜ :=
    (isLocalHomeomorphOn_iff_isOpenEmbedding_restrict _).2
      fun _ hx => ⟨_, isOpen_compl_singleton.mem_nhds hx, h4⟩
  have hi₁ := injOn_iff_injective.2 h3.injective
  have hi₂ := injOn_iff_injective.2 h4.injective
  obtain ⟨r, hr, hre, hrr⟩ :=
    Manifold3.RoundSphere.exists_isOpenEmbedding_radial (EuclideanSpace ℝ (Fin 3))
  have hr0 : ∀ q, r q ≠ 0 := fun q => hrr.le (mem_range_self q)
  have hr0' : ∀ q, i₁ (r q) ∈ ({i₁ 0}ᶜ : Set A.carrier) := fun q h => hr0 q (h1.injective h)
  have hcol : IsOpenEmbedding fun q => j₁ (i₁ (r q)) :=
    h3.comp (f := fun q => (⟨_, hr0' q⟩ : ({i₁ 0}ᶜ : Set A.carrier)))
      (IsOpenEmbedding.of_comp _ isOpen_compl_singleton.isOpenEmbedding_subtypeVal (h1.comp hr))
  set O₁ := (i₁ '' closedBall 0 1)ᶜ with hO₁
  set O₂ := (i₂ '' closedBall 0 1)ᶜ with hO₂
  have hsub₁ : O₁ ⊆ {i₁ 0}ᶜ := fun m hm hm0 => hm ⟨0, mem_closedBall_self zero_le_one, hm0.symm⟩
  have hsub₂ : O₂ ⊆ {i₂ 0}ᶜ := fun m hm hm0 => hm ⟨0, mem_closedBall_self zero_le_one, hm0.symm⟩
  have hinv : ∀ x : EuclideanSpace ℝ (Fin 3), x ≠ 0 →
      (EuclideanGeometry.inversion 0 1 x ∈ closedBall 0 1 ↔ 1 ≤ ‖x‖) := fun x hx => by
    rw [mem_closedBall, EuclideanGeometry.dist_inversion_center, one_pow,
      div_le_one (dist_pos.2 hx), dist_zero_right]
  have hsplit : ∀ x : EuclideanSpace ℝ (Fin 3), x ≠ 0 →
      (1 < ‖x‖ → j₁ (i₁ x) ∈ j₁ '' O₁) ∧ (‖x‖ < 1 → j₁ (i₁ x) ∈ j₂ '' O₂) := by
    refine fun x hx => ⟨fun h => ⟨_, fun hmem => ?_, rfl⟩, fun h => ?_⟩
    · obtain ⟨y, hy, he⟩ := hmem
      rw [h1.injective he] at hy
      exact (mem_closedBall_zero_iff.1 hy).not_gt h
    · refine ⟨_, fun hmem => ?_, (h9 x hx).symm⟩
      obtain ⟨y, hy, he⟩ := hmem
      rw [h2.injective he, hinv x hx] at hy
      exact hy.not_gt h
  have hexp : ∀ (u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (t : ℝ),
      ‖r (u, t)‖ = Real.exp t := fun u t => by
    rw [hre, norm_smul, Real.norm_of_nonneg (Real.exp_pos t).le, mem_sphere_zero_iff_norm.1 u.2,
      mul_one]
  have hU₁ : IsOpen (j₁ '' O₁) := Manifold3.isOpen_image_of_isLocalHomeomorphOn hl₁
    (((isCompact_closedBall 0 1).image h1.continuous).isClosed.isOpen_compl) hsub₁
  have hU₂ : IsOpen (j₂ '' O₂) := Manifold3.isOpen_image_of_isLocalHomeomorphOn hl₂
    (((isCompact_closedBall 0 1).image h2.continuous).isClosed.isOpen_compl) hsub₂
  have hd : Disjoint (j₁ '' O₁) (j₂ '' O₂) := by
    rw [Set.disjoint_left]
    rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
    have hmem : j₁ a ∈ j₁ '' {i₁ 0}ᶜ ∩ j₂ '' {i₂ 0}ᶜ :=
      ⟨⟨a, hsub₁ ha, rfl⟩, b, hsub₂ hb, hab⟩
    rw [h8] at hmem
    obtain ⟨_, ⟨x, hx, rfl⟩, hxa⟩ := hmem
    have hxa' : i₁ x = a := hi₁ (fun h => hx (h1.injective h)) (hsub₁ ha) hxa
    have hxb : i₂ (EuclideanGeometry.inversion 0 1 x) = b :=
      hi₂ (fun h => by
        simpa [EuclideanGeometry.inversion_eq_center'] using hx (show x = 0 by
          simpa [EuclideanGeometry.inversion_eq_center'] using h2.injective h))
        (hsub₂ hb) (by rw [← h9 x hx, hxa, hab])
    refine hb ⟨_, (hinv x hx).2 ?_, hxb⟩
    exact le_of_not_gt fun h => ha ⟨x, mem_closedBall_zero_iff.2 h.le, hxa'⟩
  have hcover : ∀ w, w ∈ j₁ '' O₁ ∪ j₂ '' O₂ ∨ w ∈ range fun u => j₁ (i₁ (r (u, 0))) := by
    have hball : ∀ x : EuclideanSpace ℝ (Fin 3), x ≠ 0 →
        j₁ (i₁ x) ∈ j₁ '' O₁ ∪ j₂ '' O₂ ∨
          j₁ (i₁ x) ∈ range fun u => j₁ (i₁ (r (u, 0))) := by
      intro x hx
      rcases lt_trichotomy ‖x‖ 1 with h | h | h
      · exact Or.inl (Or.inr ((hsplit x hx).2 h))
      · exact Or.inr ⟨⟨x, mem_sphere_zero_iff_norm.2 h⟩, by simp [hre]⟩
      · exact Or.inl (Or.inl ((hsplit x hx).1 h))
    intro w
    rcases (h7.ge (mem_univ w)) with ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩
    · by_cases h : a ∈ O₁
      · exact Or.inl (Or.inl ⟨a, h, rfl⟩)
      · obtain ⟨x, -, rfl⟩ := not_not.1 h
        exact hball x fun h' => ha (by rw [h']; rfl)
    · by_cases h : b ∈ O₂
      · exact Or.inl (Or.inr ⟨b, h, rfl⟩)
      · obtain ⟨x, -, rfl⟩ := not_not.1 h
        have hx : x ≠ 0 := fun h' => hb (by rw [h']; rfl)
        have hx' : EuclideanGeometry.inversion 0 1 x ≠ (0 : EuclideanSpace ℝ (Fin 3)) := by
          simpa [EuclideanGeometry.inversion_eq_center'] using hx
        have := hball _ hx'
        rwa [h9 _ hx', EuclideanGeometry.inversion_inversion _ one_ne_zero] at this
  have hsep : ¬ IsPreconnected (range fun u => j₁ (i₁ (r (u, 0))))ᶜ := by
    intro hpre
    obtain ⟨v⟩ : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
      (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
    have hne : ∀ t : ℝ, t ≠ 0 → j₁ (i₁ (r (v, t))) ∈
        (range fun u => j₁ (i₁ (r (u, 0))))ᶜ := fun t ht ⟨w, hw⟩ =>
      ht (congrArg Prod.snd (hcol.injective hw)).symm
    have hp := (hsplit _ (hr0 (v, 1))).1 (by rw [hexp]; exact Real.one_lt_exp_iff.2 one_pos)
    have hn := (hsplit _ (hr0 (v, -1))).2
      (by rw [hexp]; exact Real.exp_lt_one_iff.2 (by norm_num))
    obtain ⟨x, -, hx⟩ := hpre _ _ hU₁ hU₂ (fun w hw => (hcover w).resolve_right hw)
      ⟨_, hne 1 one_ne_zero, hp⟩ ⟨_, hne (-1) (by norm_num), hn⟩
    exact disjoint_left.1 hd hx.1 hx.2
  obtain ⟨f, hf, hfo, hfS⟩ := h _ hcol hsep
  have hfS' : f '' {x | ‖(x : EuclideanSpace ℝ (Fin 3))‖ = 1} = j₁ '' (i₁ '' sphere 0 1) := by
    rw [hfS]
    ext x
    constructor
    · rintro ⟨u, rfl⟩
      exact ⟨_, ⟨u, u.2, rfl⟩, by simp [hre]⟩
    · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      exact ⟨⟨u, hu⟩, by simp [hre]⟩
  rcases Manifold3.exists_isEmbedding_range_eq_compl_image_ball_of_sum hrank h1 h2 hl₁ hi₁ hl₂
      hi₂ h7 h8 h9 hf hfo hfS' with ⟨φ, hφ, hφr, hφS⟩ | ⟨φ, hφ, hφr, hφS⟩
  · exact Or.inl (Manifold3.nonempty_homeomorph_sphere_of_compl_image_ball h1 hφ hφr hφS)
  · exact Or.inr (Manifold3.nonempty_homeomorph_sphere_of_compl_image_ball h2 hφ hφr hφS)

/-- An oriented manifold homeomorphic to the product of a circle and a 2-sphere is prime: in it
every separating sphere bounds a ball. -/
theorem isPrime_of_homeomorph_circle_prod_sphere {P : OrientedManifold.{u} 3}
    (e : P.carrier ≃ₜ Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : IsPrime P := by
  have : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    Subtype.connectedSpace (isConnected_sphere (by simp [← Module.finrank_eq_rank]) 0 zero_le_one)
  have : ConnectedSpace P.carrier := e.symm.surjective.connectedSpace e.symm.continuous
  refine isPrime_of_forall_separating fun c hc hsep => ?_
  obtain ⟨f, hf, hfo, hfS⟩ := Manifold3.exists_ball_circle_prod_sphere_of_not_isPreconnected
    (e.isOpenEmbedding.comp hc) fun hpre => hsep (by
      have := hpre.image _ e.symm.continuous.continuousOn
      rwa [e.symm.image_compl, ← range_comp, show (e.symm ∘ fun v => (e ∘ c) (v, 0)) =
        fun v => c (v, 0) from funext fun v => e.symm_apply_apply _] at this)
  refine ⟨e.symm ∘ f, e.symm.isEmbedding.comp hf, ?_, ?_⟩
  · rw [image_comp]
    exact e.symm.isOpenMap _ hfo
  · rw [image_comp, hfS, ← range_comp]
    exact congrArg range (funext fun v => e.symm_apply_apply _)

end TopManifold
