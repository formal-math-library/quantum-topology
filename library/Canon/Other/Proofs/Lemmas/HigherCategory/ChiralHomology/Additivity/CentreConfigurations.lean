import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.EdgeParam
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.Additivity.AlignedBoxes
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.Additivity.PartialGrid
import Canon.Other.Proofs.Lemmas.HigherCategory.FactorizationHomology.LittleDiscsKan

/-!
# Discs in a partial grid and the configurations of their centres

Let `β` be a map of pointed sets from `m` to the occupied cells of a partial grid. A family of
embeddings of `m` discs over `β` gives the configuration of the centres of their images in the
grid. Discs of one radius around a configuration give a section, and since the radii possible for
given centres are convex, the centres are a weak equivalence.

## Main definitions

* `Canon.PartialGrid.centresMap`: the centres of the images.

## Main statements

* `Canon.PartialGrid.isWeakEquivalence_centresMap`
-/

open CategoryTheory MonoidalCategory Opposite Simplicial Function
open CartesianMonoidalCategory (fst)
open scoped unitInterval

namespace Canon

variable {n T : ℕ}

section configurationRadius

variable (y : Fin T → EuclideanSpace ℝ (Fin n)) (R : ℝ)

/-- A radius at which discs around the points of a configuration, in units of the radius `R` of
the discs which hold them, lie in these discs and are disjoint. -/
noncomputable def configurationRadius : C(configurationsIn y R, ℝ) :=
  ⟨fun x ↦ Finset.univ.inf' Finset.univ_nonempty fun p : Option (Fin T × Fin T) ↦ p.elim 1 fun q ↦
      if q.1 = q.2 then 1 - dist (x.1 q.1) (y q.1) / R else dist (x.1 q.1) (x.1 q.2) / (2 * R),
    Continuous.finset_inf'_apply _ fun p _ ↦ by
      rcases p with - | q
      · exact continuous_const
      · have h : ∀ s, Continuous fun x : configurationsIn y R ↦ x.1 s := fun s ↦
          (continuous_apply s).comp continuous_subtype_val
        simp only [Option.elim_some]
        split_ifs
        · exact continuous_const.sub (((h _).dist continuous_const).div_const _)
        · exact ((h _).dist (h _)).div_const _⟩

variable {y R}

theorem configurationRadius_pos (hR : 0 < R) (x : configurationsIn y R) :
    0 < configurationRadius y R x := by
  refine (Finset.lt_inf'_iff Finset.univ_nonempty).2 fun p _ ↦ ?_
  rcases p with - | q
  · exact one_pos
  simp only [Option.elim_some]
  split_ifs with h
  · rw [sub_pos, div_lt_one hR]
    exact x.2.2 _
  · exact div_pos (dist_pos.2 (x.2.1.ne h)) (by positivity)

theorem configurationRadius_le_room (x : configurationsIn y R) (s : Fin T) :
    configurationRadius y R x ≤ 1 - dist (x.1 s) (y s) / R :=
  (Finset.inf'_le _ (Finset.mem_univ (some (s, s)))).trans_eq (if_pos rfl)

theorem configurationRadius_le_gap (x : configurationsIn y R) {s s' : Fin T} (h : s ≠ s') :
    configurationRadius y R x ≤ dist (x.1 s) (x.1 s') / (2 * R) :=
  (Finset.inf'_le _ (Finset.mem_univ (some (s, s')))).trans_eq (if_neg h)

end configurationRadius

namespace RectilinearFamily

variable {X Y : SegalGamma} {l : ℕ} (z z' : RectilinearFamily n X Y l) (hm : z'.map = z.map)
  (hc : z'.centre = z.centre)

/-- Two families with the same centres, joined linearly in their radii. -/
noncomputable def blendRadii (t : C(TopologicalSimplex l, I)) : RectilinearFamily n X Y l where
  map := z.map
  centre := z.centre
  radius i := ⟨fun p ↦ (1 - (t p : ℝ)) * z.radius i p + t p * z'.radius i p, by fun_prop⟩
  radius_pos i p := by
    rcases (t p).2.1.eq_or_lt with h | h
    · simp [← h, z.radius_pos i p]
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 (t p).2.2) (z.radius_pos i p).le)
        (mul_pos h (z'.radius_pos i p))
  inside i p h := by
    have h' := z'.inside i p (by rwa [hm])
    rw [hc] at h'
    show ‖z.centre i p‖ + ((1 - (t p : ℝ)) * z.radius i p + t p * z'.radius i p) ≤ 1
    nlinarith [z.inside i p h, (t p).2.1, (t p).2.2]
  separated i j p hne h e := by
    have h' := z'.separated i j p hne (by rwa [hm]) (by rwa [hm])
    rw [hc] at h'
    show ((1 - (t p : ℝ)) * z.radius i p + t p * z'.radius i p) +
      ((1 - (t p : ℝ)) * z.radius j p + t p * z'.radius j p) ≤ dist (z.centre i p) (z.centre j p)
    nlinarith [z.separated i j p hne h e, (t p).2.1, (t p).2.2]
  centre_of_none := z.centre_of_none
  radius_of_none i h := ContinuousMap.ext fun p ↦ by
    simp [z.radius_of_none i h, z'.radius_of_none i (by rwa [hm])]
  radius_of_dim_zero h i := ContinuousMap.ext fun p ↦ by
    simp [z.radius_of_dim_zero h i, z'.radius_of_dim_zero h i]

theorem blendRadii_of_zero (t : C(TopologicalSimplex l, I)) (ht : ∀ p, (t p : ℝ) = 0) :
    z.blendRadii z' hm hc t = z :=
  RectilinearFamily.ext rfl rfl (funext fun i ↦ ContinuousMap.ext fun p ↦ by simp [blendRadii, ht])

theorem blendRadii_of_one (t : C(TopologicalSimplex l, I)) (ht : ∀ p, (t p : ℝ) = 1) :
    z.blendRadii z' hm hc t = z' :=
  RectilinearFamily.ext hm.symm hc.symm
    (funext fun i ↦ ContinuousMap.ext fun p ↦ by simp [blendRadii, ht])

end RectilinearFamily

namespace PartialGrid

variable {Y : PartialGrid n} {m : SegalGamma} {β : m ⟶ Y.size} {e : Fin T → Fin m.card}
  {f : Fin T → Fin Y.size.card} {l : ℕ}

/-- The centres of the images of a family over `β` form configurations. -/
theorem mem_configurationsIn_centres (he : Injective e) (hf : ∀ s, β.toFun (e s) = some (f s))
    (z : RectilinearFamily n m Y.size l) (hz : z.map = β) (p : TopologicalSimplex l) :
    (fun s ↦ Y.centre (f s) + Y.radius • z.centre (e s) p) ∈
      configurationsIn (fun s ↦ Y.centre (f s)) Y.radius := by
  have hd : ∀ s, dist (Y.centre (f s) + Y.radius • z.centre (e s) p) (Y.centre (f s)) <
      Y.radius := fun s ↦ by
    have h := z.inside (e s) p (by simp [hz, hf])
    rw [dist_self_add_left, norm_smul, Real.norm_of_nonneg Y.radius_pos.le]
    nlinarith [z.radius_pos (e s) p, Y.radius_pos]
  refine ⟨fun s s' h ↦ ?_, hd⟩
  by_contra hne
  by_cases ht : f s = f s'
  · have h' := z.separated (e s) (e s') p (he.ne hne) (by simp [hz, hf]) (by simp [hz, hf, ht])
    have hc : z.centre (e s) p = z.centre (e s') p := by
      simpa [ht, Y.radius_pos.ne'] using h
    rw [hc, dist_self] at h'
    linarith [z.radius_pos (e s) p, z.radius_pos (e s') p]
  · have h₁ := hd s
    have h₂ := hd s'
    rw [show Y.centre (f s) + Y.radius • z.centre (e s) p =
      Y.centre (f s') + Y.radius • z.centre (e s') p from h] at h₁
    linarith [Y.two_radius_le_dist ht, dist_triangle_left (Y.centre (f s)) (Y.centre (f s'))
      (Y.centre (f s') + Y.radius • z.centre (e s') p)]

/-- The centres of the images of a family, as a family of configurations. -/
noncomputable def centres (he : Injective e) (hf : ∀ s, β.toFun (e s) = some (f s))
    (z : RectilinearFamily n m Y.size l) (hz : z.map = β) :
    C(TopologicalSimplex l, configurationsIn (fun s ↦ Y.centre (f s)) Y.radius) :=
  ⟨fun p ↦ ⟨fun s ↦ Y.centre (f s) + Y.radius • z.centre (e s) p,
    mem_configurationsIn_centres he hf z hz p⟩, by fun_prop⟩

/-- **The centres of the images**, as configurations in the discs of their targets. -/
noncomputable def centresMap (he : Injective e) (hf : ∀ s, β.toFun (e s) = some (f s)) :
    (LittleDiscs.mapPart n m Y.size (· = β) : SSet.{0}) ⟶
      TopCat.toSSet.obj (configurationSpaceIn (fun s ↦ Y.centre (f s)) Y.radius) where
  app L := ↾fun z ↦ (TopCat.toSSetObjEquiv _ L).symm (centres he hf z.1 z.2)
  naturality L L' u := ConcreteCategory.hom_ext _ _ fun z ↦
    (TopCat.toSSetObjEquiv _ L').injective (ContinuousMap.ext fun p ↦ by
      refine Eq.trans ?_ (toSSetObjEquiv_map_apply u _ p).symm
      show TopCat.toSSetObjEquiv _ L' ((TopCat.toSSetObjEquiv _ L').symm _) p =
        TopCat.toSSetObjEquiv _ L ((TopCat.toSSetObjEquiv _ L).symm _) _
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      rfl)

/-- The centre, in the units of its target disc, of a disc around a point of a configuration. -/
noncomputable def discCentre (x : C(TopologicalSimplex l,
    configurationsIn (fun s ↦ Y.centre (f s)) Y.radius)) (s : Fin T) :
    C(TopologicalSimplex l, EuclideanSpace ℝ (Fin n)) :=
  ⟨fun p ↦ Y.radius⁻¹ • ((x p).1 s - Y.centre (f s)),
    ((((continuous_apply s).comp (continuous_subtype_val.comp x.continuous)).sub
      continuous_const).const_smul Y.radius⁻¹ :)⟩

/-- Discs of one radius around a family of configurations. -/
noncomputable def discsAround (hn : n ≠ 0) (he : Injective e)
    (hf : ∀ s, β.toFun (e s) = some (f s)) (honto : ∀ i, β.toFun i ≠ none → i ∈ Set.range e)
    (x : C(TopologicalSimplex l, configurationsIn (fun s ↦ Y.centre (f s)) Y.radius)) :
    RectilinearFamily n m Y.size l where
  map := β
  centre := Function.extend e (discCentre x) fun _ ↦ ContinuousMap.const _ 0
  radius := Function.extend e (fun _ ↦ (configurationRadius _ _).comp x)
    fun _ ↦ ContinuousMap.const _ 1
  radius_pos i p := by
    by_cases h : i ∈ Set.range e
    · obtain ⟨s, rfl⟩ := h
      rw [he.extend_apply]
      exact configurationRadius_pos Y.radius_pos (x p)
    · rw [Function.extend_apply' _ _ _ h]
      exact one_pos
  inside i p h := by
    obtain ⟨s, rfl⟩ := honto i h
    rw [he.extend_apply, he.extend_apply]
    show ‖Y.radius⁻¹ • ((x p).1 s - Y.centre (f s))‖ + configurationRadius _ _ (x p) ≤ 1
    rw [norm_smul, norm_inv, Real.norm_of_nonneg Y.radius_pos.le, ← dist_eq_norm, inv_mul_eq_div]
    linarith [configurationRadius_le_room (x p) s]
  separated i j p hne h hij := by
    obtain ⟨s, rfl⟩ := honto i h
    obtain ⟨s', rfl⟩ := honto j (hij ▸ h)
    have hs : s ≠ s' := fun hss ↦ hne (congrArg e hss)
    have ht : f s = f s' := Option.some.inj ((hf s).symm.trans (hij.trans (hf s')))
    rw [he.extend_apply, he.extend_apply, he.extend_apply, he.extend_apply]
    show configurationRadius _ _ (x p) + configurationRadius _ _ (x p) ≤
      dist (Y.radius⁻¹ • ((x p).1 s - Y.centre (f s))) (Y.radius⁻¹ • ((x p).1 s' - Y.centre (f s')))
    have hle := configurationRadius_le_gap (x p) hs
    rw [← ht, dist_smul₀, norm_inv, Real.norm_of_nonneg Y.radius_pos.le, dist_sub_right,
      inv_mul_eq_div]
    rw [div_mul_eq_div_div_swap, le_div_iff₀ two_pos] at hle
    linarith
  centre_of_none i h := Function.extend_apply' _ _ _ <| by
    rintro ⟨s, rfl⟩
    exact Option.some_ne_none _ ((hf s).symm.trans h)
  radius_of_none i h := Function.extend_apply' _ _ _ <| by
    rintro ⟨s, rfl⟩
    exact Option.some_ne_none _ ((hf s).symm.trans h)
  radius_of_dim_zero h := absurd h hn

variable (hn : n ≠ 0) (he : Injective e) (hf : ∀ s, β.toFun (e s) = some (f s))
  (honto : ∀ i, β.toFun i ≠ none → i ∈ Set.range e)

theorem discsAround_comap {l' : ℕ} (u : C(TopologicalSimplex l', TopologicalSimplex l))
    (x : C(TopologicalSimplex l, configurationsIn (fun s ↦ Y.centre (f s)) Y.radius)) :
    (discsAround hn he hf honto x).comap u = discsAround hn he hf honto (x.comp u) := by
  refine RectilinearFamily.ext rfl (funext fun i ↦ ?_) (funext fun i ↦ ?_) <;>
    simp only [RectilinearFamily.comap, discsAround] <;>
    by_cases h : i ∈ Set.range e
  all_goals first
    | (rw [Function.extend_apply' _ _ _ h, Function.extend_apply' _ _ _ h]; rfl)
    | (obtain ⟨s, rfl⟩ := h; rw [he.extend_apply, he.extend_apply]; rfl)

theorem centres_discsAround
    (x : C(TopologicalSimplex l, configurationsIn (fun s ↦ Y.centre (f s)) Y.radius)) :
    centres he hf (discsAround hn he hf honto x) rfl = x := by
  refine ContinuousMap.ext fun p ↦ Subtype.ext (funext fun s ↦ ?_)
  show Y.centre (f s) + Y.radius • Function.extend e (discCentre x) _ (e s) p = _
  rw [he.extend_apply]
  show Y.centre (f s) + Y.radius • Y.radius⁻¹ • ((x p).1 s - Y.centre (f s)) = _
  rw [smul_inv_smul₀ Y.radius_pos.ne', add_sub_cancel]

theorem centre_discsAround_centres (z : RectilinearFamily n m Y.size l) (hz : z.map = β) :
    (discsAround hn he hf honto (centres he hf z hz)).centre = z.centre := by
  refine funext fun i ↦ ?_
  simp only [discsAround]
  by_cases h : i ∈ Set.range e
  · obtain ⟨s, rfl⟩ := h
    rw [he.extend_apply]
    refine ContinuousMap.ext fun p ↦ ?_
    show Y.radius⁻¹ • (Y.centre (f s) + Y.radius • z.centre (e s) p - Y.centre (f s)) = _
    rw [add_sub_cancel_left, inv_smul_smul₀ Y.radius_pos.ne']
  · rw [Function.extend_apply' _ _ _ h,
      z.centre_of_none i (by_contra fun h' ↦ h (honto i (by rwa [← hz])))]

/-- The discs around configurations, as a map. -/
noncomputable def discsAroundMap :
    TopCat.toSSet.obj (configurationSpaceIn (fun s ↦ Y.centre (f s)) Y.radius) ⟶
      (LittleDiscs.mapPart n m Y.size (· = β) : SSet.{0}) where
  app L := ↾fun x ↦ ⟨discsAround hn he hf honto
    ((configurationSpaceIn (fun s ↦ Y.centre (f s)) Y.radius).toSSetObjEquiv L x), rfl⟩
  naturality _ _ u := ConcreteCategory.hom_ext _ _ fun x ↦ Subtype.ext
    ((congrArg (discsAround hn he hf honto)
      (ContinuousMap.ext fun p ↦ toSSetObjEquiv_map_apply u x p)).trans
        (discsAround_comap hn he hf honto _ _).symm)

theorem discsAroundMap_comp_centresMap :
    discsAroundMap hn he hf honto ≫ centresMap he hf = 𝟙 _ :=
  SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun _ ↦
    (TopCat.toSSetObjEquiv _ L).injective (((TopCat.toSSetObjEquiv _ L).apply_symm_apply _).trans
      (centres_discsAround hn he hf honto _))

theorem centresMap_comp_discsAroundMap_apply {L : SimplexCategoryᵒᵖ}
    (z : (LittleDiscs.mapPart n m Y.size (· = β) : SSet.{0}).obj L) :
    ((centresMap he hf ≫ discsAroundMap hn he hf honto).app L z).1 =
      discsAround hn he hf honto (centres he hf z.1 z.2) :=
  congrArg (discsAround hn he hf honto) ((TopCat.toSSetObjEquiv _ L).apply_symm_apply _)

/-- A simplex over `β` with its radii moved, at the times of a simplex of the interval, from
those of the discs around its configuration of centres. -/
noncomputable def blendSimplex {L : SimplexCategoryᵒᵖ}
    (z : (LittleDiscs.mapPart n m Y.size (· = β) : SSet.{0}).obj L)
    (t : C(TopologicalSimplex L.unop.len, I)) : RectilinearFamily n m Y.size L.unop.len :=
  (discsAround hn he hf honto (centres he hf z.1 z.2)).blendRadii z.1 z.2
    (centre_discsAround_centres hn he hf honto z.1 z.2).symm t

theorem blendSimplex_map {L L' : SimplexCategoryᵒᵖ} (u : L ⟶ L')
    (z : (LittleDiscs.mapPart n m Y.size (· = β) : SSet.{0}).obj L)
    (t : C(TopologicalSimplex L.unop.len, I)) :
    blendSimplex hn he hf honto ((LittleDiscs.mapPart n m Y.size (· = β) : SSet.{0}).map u z)
        (t.comp (TopologicalSimplex.map u.unop)) =
      (blendSimplex hn he hf honto z t).comap (TopologicalSimplex.map u.unop) := by
  have h := discsAround_comap hn he hf honto (TopologicalSimplex.map u.unop)
    (centres he hf z.1 z.2)
  refine RectilinearFamily.ext rfl (congrArg (fun d ↦ d.centre) h).symm
    (funext fun i ↦ ContinuousMap.ext fun p ↦ ?_)
  exact congrArg (fun r : ℝ ↦ (1 - (t (TopologicalSimplex.map u.unop p) : ℝ)) * r +
    t (TopologicalSimplex.map u.unop p) * z.1.radius i (TopologicalSimplex.map u.unop p))
    (congrArg (fun d : RectilinearFamily n m Y.size L'.unop.len ↦ d.radius i p) h).symm

/-- The homotopy of the radii. -/
noncomputable def radiiHomotopy :
    SSet.Homotopy (centresMap he hf ≫ discsAroundMap hn he hf honto)
      (𝟙 (LittleDiscs.mapPart n m Y.size (· = β) : SSet.{0})) where
  h :=
    { app := fun L ↦ ↾fun q ↦ ⟨blendSimplex hn he hf honto q.1 (Bordism.edgeParam q.2), rfl⟩
      naturality := fun _ _ u ↦ ConcreteCategory.hom_ext _ _ fun q ↦ Subtype.ext <| by
        show blendSimplex hn he hf honto
            ((LittleDiscs.mapPart n m Y.size (· = β) : SSet.{0}).map u q.1)
            (Bordism.edgeParam ((Δ[1] : SSet.{0}).map u q.2)) = _
        rw [Bordism.edgeParam_map]
        exact blendSimplex_map hn he hf honto u q.1 (Bordism.edgeParam q.2) }
  h₀ := SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun z ↦ Subtype.ext <| by
    refine Eq.trans ?_ (centresMap_comp_discsAroundMap_apply hn he hf honto z).symm
    exact RectilinearFamily.blendRadii_of_zero (discsAround hn he hf honto (centres he hf z.1 z.2))
      z.1 z.2 (centre_discsAround_centres hn he hf honto z.1 z.2).symm _ (Bordism.edgeParam_ι₀ z)
  h₁ := SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun z ↦ Subtype.ext
    (RectilinearFamily.blendRadii_of_one (discsAround hn he hf honto (centres he hf z.1 z.2))
      z.1 z.2 (centre_discsAround_centres hn he hf honto z.1 z.2).symm _
        (Bordism.edgeParam_ι₁ z))
  rel := SSet.hom_ext fun _ ↦ by ext ⟨⟨x, hx⟩, _⟩; simp at hx

include honto in
/-- **The families over `β` model the configurations of their centres.** -/
theorem isWeakEquivalence_centresMap (hn : n ≠ 0) :
    IsWeakEquivalence (centresMap (Y := Y) he hf) :=
  .of_homotopy_inverse _ (discsAroundMap hn he hf honto) (radiiHomotopy hn he hf honto)
    { h := fst _ _
      h₀ := by rw [discsAroundMap_comp_centresMap]; simp [SSet.ι₀]
      h₁ := by simp [SSet.ι₁]
      rel := SSet.hom_ext fun _ ↦ by ext ⟨⟨x, hx⟩, _⟩; simp at hx }

end PartialGrid

end Canon
