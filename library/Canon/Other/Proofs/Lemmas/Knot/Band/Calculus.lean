import Canon.Other.Proofs.Lemmas.Knot.Band.Surgery

/-!
# Calculus of band configurations

Configurations are carried along isotopies, restricted to some of their sites, descend to the
surgeries at the other sites, and are combined when a surgered link carries sites away from the
surgered ones. In each case the surgeries correspond.
-/

noncomputable section

open Set Filter Function Metric
open scoped Topology ContDiff

namespace Canon

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

namespace BandConfiguration

variable {X X' Y Z : Link} {ι κ : Type*} (C : BandConfiguration X ι)

section carry

variable {e : Fin X.numComponents ≃ Fin X'.numComponents} {ψ : AmbientIsotopy}
  {g : Fin X.numComponents → CircleReparam}
  (h : ∀ i t, ψ.toFun 1 (X.curve i t) = X'.curve (e i) ((g i).toFun t))

include h in
/-- A point of the carried link comes from one of the link, with the velocity carried along. -/
lemma exists_velocity_carry {k : Fin X'.numComponents} {s : ℝ} {x : E3}
    (hx : X'.curve k s = ψ.toFun 1 x) :
    ∃ i t, X.curve i t = x ∧ ∃ r : ℝ, 0 < r ∧
      deriv (X'.curve k) s = r • fderiv ℝ (ψ.toFun 1) x (deriv (X.curve i) t) := by
  obtain ⟨t, ht⟩ := (g (e.symm k)).surjective s
  have hxt : X.curve (e.symm k) t = x := ψ.injective_at 1 (by
    rw [h, e.apply_symm_apply, ht, hx])
  refine ⟨e.symm k, t, hxt, (deriv (g (e.symm k)).toFun t)⁻¹,
    inv_pos.2 ((g (e.symm k)).deriv_pos t), ?_⟩
  have h1 : HasDerivAt (fun u => ψ.toFun 1 (X.curve (e.symm k) u))
      (fderiv ℝ (ψ.toFun 1) x (deriv (X.curve (e.symm k)) t)) t := by
    rw [← hxt]
    exact ((ψ.smooth_at 1).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
      ((X.smooth _).differentiable (by simp) t).hasDerivAt
  have h2 : HasDerivAt (fun u => X'.curve k ((g (e.symm k)).toFun u))
      (deriv (g (e.symm k)).toFun t • deriv (X'.curve k) s) t :=
    (((X'.smooth k).differentiable (by simp) s).hasDerivAt).scomp_of_eq t
      ((g (e.symm k)).differentiable t).hasDerivAt ht.symm
  rw [show (fun u => ψ.toFun 1 (X.curve (e.symm k) u)) =
    fun u => X'.curve k ((g (e.symm k)).toFun u) from funext fun u => by
      rw [h, e.apply_symm_apply]] at h1
  rw [h1.unique h2, inv_smul_smul₀ ((g (e.symm k)).deriv_pos t).ne']

include h in
/-- The carried link covers the carried points. -/
lemma image_carry : X'.image = ψ.toFun 1 '' X.image := by
  ext y
  simp only [Link.image, mem_iUnion, mem_range, mem_image]
  constructor
  · rintro ⟨k, s, rfl⟩
    obtain ⟨i, t, hit, -⟩ := exists_velocity_carry h (x := ψ.invFun 1 (X'.curve k s))
      (ψ.right_inv 1 _).symm
    exact ⟨_, ⟨i, t, hit⟩, ψ.right_inv 1 _⟩
  · rintro ⟨_, ⟨i, t, rfl⟩, rfl⟩
    exact ⟨e i, (g i).toFun t, (h i t).symm⟩

/-- A configuration carried by an isotopy. -/
def carry : BandConfiguration X' ι where
  place i := (C.place i).trans ψ
  disjoint i j hij := by
    show Disjoint ((fun p => ψ.toFun 1 ((C.place i).toFun 1 p)) '' _)
      ((fun p => ψ.toFun 1 ((C.place j).toFun 1 p)) '' _)
    simpa only [image_image] using (C.disjoint hij).image
      (injOn_of_injective (ψ.injective_at 1)) (subset_univ _) (subset_univ _)
  mem_image_iff i p hp := by
    show ψ.toFun 1 _ ∈ _ ↔ _
    rw [image_carry h, (ψ.injective_at 1).mem_set_image]
    exact C.mem_image_iff i p hp
  direction i p hp k t e' := by
    obtain ⟨l, u, hlu, r, hr, hd⟩ := exists_velocity_carry h e'
    obtain ⟨c, hc, hd'⟩ := C.direction i p hp l u hlu
    refine ⟨r * c, by rw [mul_assoc]; exact mul_pos hr hc, ?_⟩
    rw [hd, hd', map_smul, smul_smul]
    congr 1
    exact (congrArg (fun T => T (EuclideanSpace.single 1 1))
      (fderiv_comp p ((ψ.smooth_at 1).differentiable (by simp) _)
        (((C.place i).smooth_at 1).differentiable (by simp) p))).symm

/-- A carried site is the site carried. -/
lemma site_carry (i : ι) : (C.carry h).site i = ψ.toFun 1 '' C.site i := by
  rw [site, site, image_image]
  rfl

/-- The surgeries of a carried configuration are the surgeries carried. -/
lemma IsSurgery.carry {C : BandConfiguration X ι} {S : Finset ι} (hY : C.IsSurgery S Y) :
    (C.carry h).IsSurgery S (Y.move ψ) := by
  refine ⟨?_, fun k l s t hkl ht => ?_⟩
  · rw [image_carry (X := Y) (X' := Y.move ψ) (e := Equiv.refl _) (g := fun _ => .id)
      fun _ _ => rfl, hY.1, surgeryImage, surgeryImage, image_union,
      image_sdiff (ψ.injective_at 1), image_iUnion₂, image_iUnion₂, ← image_carry h]
    simp only [site_carry, image_image]
    rfl
  · obtain ⟨i, u, hiu, r, hr, hd⟩ := exists_velocity_carry h (x := Y.curve k s) hkl.symm
    obtain ⟨a, ha, hd'⟩ := hY.2 k i s u hiu.symm fun j hj hm => by
      refine ht j hj ?_
      rw [site_carry, ← hkl]
      exact ⟨_, hiu ▸ hm, rfl⟩
    refine ⟨a / r, div_pos ha hr, ?_⟩
    have e1 : deriv ((Y.move ψ).curve k) s =
        fderiv ℝ (ψ.toFun 1) (Y.curve k s) (deriv (Y.curve k) s) :=
      (((ψ.smooth_at 1).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s
        ((Y.smooth k).differentiable (by simp) s).hasDerivAt).deriv
    rw [e1, hd', map_smul, hd, smul_smul, div_mul_cancel₀ _ hr.ne']

/-- A carried configuration joins what the configuration joins. -/
lemma Joins.carry {C : BandConfiguration X ι} {k l : Fin X.numComponents} (hkl : C.Joins k l) :
    (C.carry h).Joins (e k) (e l) := by
  obtain ⟨i, s, t, hs, ht⟩ := hkl
  refine ⟨i, (g k).toFun s, (g l).toFun t, ?_, ?_⟩ <;> rw [site_carry, ← h]
  exacts [mem_image_of_mem _ hs, mem_image_of_mem _ ht]

/-- A carried configuration joins all components when the configuration does. -/
lemma IsConnected.carry {C : BandConfiguration X ι} (hC : C.IsConnected) :
    (C.carry h).IsConnected := by
  have key : ∀ {k l}, Relation.EqvGen C.Joins k l →
      Relation.EqvGen (C.carry h).Joins (e k) (e l) := fun {k l} hkl => by
    induction hkl with
    | rel x y hxy => exact .rel _ _ (hxy.carry h)
    | refl x => exact .refl _
    | symm _ _ _ ih => exact ih.symm _ _
    | trans _ _ _ _ _ ih ih' => exact ih.trans _ _ _ ih'
  intro k l
  simpa using key (hC (e.symm k) (e.symm l))

end carry

/-- The configuration of some of the sites. -/
def comap (f : κ ↪ ι) : BandConfiguration X κ where
  place j := C.place (f j)
  disjoint _ _ hij := C.disjoint (f.injective.ne hij)
  mem_image_iff j := C.mem_image_iff (f j)
  direction j := C.direction (f j)

/-- A surgery at some of the sites is one in the configuration of these sites. -/
lemma isSurgery_comap {f : κ ↪ ι} {T : Finset κ} :
    (C.comap f).IsSurgery T Y ↔ C.IsSurgery (T.map f) Y := by
  simp [IsSurgery, surgeryImage, site, comap]

/-- Removing `U` and putting in `A`, then removing `V`, which misses `A`, and putting in `B`. -/
private lemma sdiff_union_sdiff_union {α : Type*} {P U A V B : Set α} (h : Disjoint A V) :
    ((P \ U) ∪ A) \ V ∪ B = (P \ (U ∪ V)) ∪ (A ∪ B) := by
  ext x
  have hAV : x ∈ A → x ∉ V := fun hA => disjoint_left.1 h hA
  simp only [mem_union, Set.mem_sdiff]
  tauto

/-- Outside the surgered sites the surgered point set is the link. -/
lemma IsSurgery.mem_image_iff_of_notMem {C : BandConfiguration X ι} {S : Finset ι}
    (hY : C.IsSurgery S Y) {x : E3}
    (hx : ∀ i ∈ S, x ∉ C.site i) : x ∈ Y.image ↔ x ∈ X.image := by
  rw [hY.1]
  exact C.mem_surgeryImage_iff_of_notMem_core fun i hi hc =>
    hx i hi (image_mono (siteCore_subset_ball.trans ball_subset_closedBall) hc)

/-- Away from the surgered sites a link and its surgery run the same way. -/
lemma IsSurgery.exists_velocity {C : BandConfiguration X ι} {S : Finset ι}
    (hY : C.IsSurgery S Y) {x : E3}
    (hx : x ∈ X.image) (hxS : ∀ i ∈ S, x ∉ C.site i) :
    ∃ k s l t, Y.curve k s = x ∧ X.curve l t = x ∧ ∃ r : ℝ, 0 < r ∧
      deriv (Y.curve k) s = r • deriv (X.curve l) t := by
  obtain ⟨k, s, hks⟩ := mem_iUnion.1 ((hY.mem_image_iff_of_notMem hxS).2 hx)
  obtain ⟨l, t, hlt⟩ := mem_iUnion.1 hx
  exact ⟨k, s, l, t, hks, hlt, hY.2 k l s t (hks.trans hlt.symm) (hlt ▸ hxS)⟩

/-- On a surgery, the configuration of other sites. -/
def residual {S : Finset ι} (hY : C.IsSurgery S Y) (f : κ ↪ ι) (hf : ∀ j, f j ∉ S) :
    BandConfiguration Y κ where
  place j := C.place (f j)
  disjoint _ _ hij := C.disjoint (f.injective.ne hij)
  mem_image_iff j p hp := by
    rw [hY.mem_image_iff_of_notMem fun i hi hm => hf j (by
      rwa [C.eq_of_mem_site (i := f j) ⟨p, hp, rfl⟩ hm])]
    exact C.mem_image_iff (f j) p hp
  direction j p hp k t e := by
    have hx := (C.mem_image_iff (f j) p hp.1).2 hp
    obtain ⟨k', s', l, u, hk, hl, r, hr, hd⟩ := hY.exists_velocity hx fun i hi hm =>
      hf j (by rwa [C.eq_of_mem_site (i := f j) ⟨p, hp.1, rfl⟩ hm])
    obtain ⟨c, hc, hd'⟩ := C.direction (f j) p hp l u hl
    refine ⟨r * c, by rw [mul_assoc]; exact mul_pos hr hc, ?_⟩
    rw [Y.deriv_eq_of_curve_eq (e.trans hk.symm), hd, hd', smul_smul]

/-- A surgery on a surgery is the surgery at both sets of sites. -/
lemma IsSurgery.of_residual {C : BandConfiguration X ι} [DecidableEq ι] {S : Finset ι}
    {hY : C.IsSurgery S Y} {f : κ ↪ ι} {hf : ∀ j, f j ∉ S} {T : Finset κ}
    (hZ : (C.residual hY f hf).IsSurgery T Z) :
    C.IsSurgery (S ∪ T.map f) Z := by
  have hdis : Disjoint (⋃ i ∈ S, (C.place i).toFun 1 '' siteCaps) (⋃ j ∈ T, C.site (f j)) := by
    refine disjoint_left.2 fun x hx hx' => ?_
    obtain ⟨i, hi, p, hp, rfl⟩ := mem_iUnion₂.1 hx
    obtain ⟨j, -, hj⟩ := mem_iUnion₂.1 hx'
    exact hf j (C.eq_of_mem_site ⟨p, hp.1, rfl⟩ hj ▸ hi : f j ∈ S)
  refine ⟨?_, fun k l s t e ht => ?_⟩
  · have e1 : (⋃ i ∈ S ∪ T.map f, C.site i) = (⋃ i ∈ S, C.site i) ∪ ⋃ j ∈ T, C.site (f j) := by
      ext x
      simp [or_and_right, exists_or]
    have e2 : (⋃ i ∈ S ∪ T.map f, (C.place i).toFun 1 '' siteCaps) =
        (⋃ i ∈ S, (C.place i).toFun 1 '' siteCaps) ∪
          ⋃ j ∈ T, (C.place (f j)).toFun 1 '' siteCaps := by
      ext x
      simp [or_and_right, exists_or]
    rw [hZ.1]
    show (Y.image \ ⋃ j ∈ T, C.site (f j)) ∪ (⋃ j ∈ T, (C.place (f j)).toFun 1 '' siteCaps) = _
    rw [hY.1, surgeryImage, surgeryImage, e1, e2, sdiff_union_sdiff_union hdis]
  · obtain ⟨k', s', l', t', hk, hl, r, hr, hd⟩ :=
      hY.exists_velocity (mem_iUnion.2 ⟨l, t, rfl⟩) fun i hi =>
        ht i (Finset.mem_union_left _ hi)
    obtain ⟨a, ha, hd'⟩ := hZ.2 k k' s s' (e.trans hk.symm) fun j hj hm => by
      refine ht (f j) (Finset.mem_union_right _ (Finset.mem_map_of_mem f hj)) ?_
      rwa [hk] at hm
    exact ⟨a * r, mul_pos ha hr, by
      rw [hd', hd, X.deriv_eq_of_curve_eq hl, smul_smul]⟩

/-- A surgered link with sites away from the surgered ones gives a configuration of both kinds of
sites on the old link. -/
def combine [Fintype κ] (C₀ : BandConfiguration X κ) (hY : C₀.IsSurgery Finset.univ Y)
    (C' : BandConfiguration Y ι) (h : ∀ i j, Disjoint (C'.site i) (C₀.site j)) :
    BandConfiguration X (ι ⊕ κ) where
  place := Sum.elim C'.place C₀.place
  disjoint := by
    rintro (i | i) (j | j) hij
    exacts [C'.disjoint fun e => hij (by rw [e]), h i j, (h j i).symm,
      C₀.disjoint fun e => hij (by rw [e])]
  mem_image_iff := by
    rintro (i | j) p hp
    · show (C'.place i).toFun 1 p ∈ _ ↔ _
      rw [← hY.mem_image_iff_of_notMem fun j _ => disjoint_left.1 (h i j) ⟨p, hp, rfl⟩]
      exact C'.mem_image_iff i p hp
    · exact C₀.mem_image_iff j p hp
  direction := by
    rintro (i | j) p hp k t e
    · obtain ⟨k', s', l, u, hk, hl, r, hr, hd⟩ := hY.exists_velocity
        (mem_iUnion.2 ⟨k, t, e⟩) fun j _ => disjoint_left.1 (h i j) ⟨p, hp.1, rfl⟩
      obtain ⟨c, hc, hd'⟩ := C'.direction i p hp k' s' hk
      refine ⟨c / r, by rw [div_mul_eq_mul_div]; exact div_pos hc hr, ?_⟩
      rw [X.deriv_eq_of_curve_eq (e.trans hl.symm)]
      have h3 : r • deriv (X.curve l) u =
          c • fderiv ℝ ((C'.place i).toFun 1) p (EuclideanSpace.single 1 1) := hd.symm.trans hd'
      show _ = (c / r) • fderiv ℝ ((C'.place i).toFun 1) p (EuclideanSpace.single 1 1)
      rw [div_eq_inv_mul, ← smul_smul, ← h3, inv_smul_smul₀ hr.ne']
    · exact C₀.direction j p hp k t e

/-- A surgery of the surgered link is the surgery of the combined configuration at its sites and
all the old ones. -/
lemma IsSurgery.combine [Fintype κ] {C₀ : BandConfiguration X κ}
    {hY : C₀.IsSurgery Finset.univ Y} {C' : BandConfiguration Y ι}
    {h : ∀ i j, Disjoint (C'.site i) (C₀.site j)} {T : Finset ι} (hZ : C'.IsSurgery T Z) :
    (BandConfiguration.combine C₀ hY C' h).IsSurgery (T.disjSum Finset.univ) Z := by
  classical
  set D := BandConfiguration.combine C₀ hY C' h
  have hS : D.IsSurgery (Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩) Y :=
    (D.isSurgery_comap (f := ⟨Sum.inr, Sum.inr_injective⟩)).1 hY
  have hf : ∀ j : ι, (⟨Sum.inl, Sum.inl_injective⟩ : ι ↪ ι ⊕ κ) j ∉
      (Finset.univ : Finset κ).map ⟨Sum.inr, Sum.inr_injective⟩ := fun j => by simp
  have hZ' : (D.residual hS ⟨Sum.inl, Sum.inl_injective⟩ hf).IsSurgery T Z := hZ
  have e : T.disjSum (Finset.univ : Finset κ) =
      Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩ ∪ T.map ⟨Sum.inl, Sum.inl_injective⟩ := by
    ext (x | x) <;> simp
  rw [e]
  exact IsSurgery.of_residual (hY := hS) (hf := hf) hZ'

end BandConfiguration

end Canon
