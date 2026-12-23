import Canon.Lemmas.PL.AffineGerm
import Canon.Lemmas.StatementNotions.PLManifold.Cube

/-!
# Maps that are piecewise linear after composition with piecewise-linear maps from convex bodies

A map on a set covered by the images of finitely many piecewise-linear maps from convex bodies is
piecewise linear if its composites with these maps are.  In particular a map that a
piecewise-linear map descends to along a piecewise-linear identification is piecewise linear.

## Main results

* `PLBlob.isPL_of_forall_comp`: the criterion.
* `PLBlob.isPL_of_comp`: the case of a product with a standard simplex.
-/

open Filter Set Topology

namespace PLBlob

variable {E U V W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup U]
  [NormedSpace ℝ U] [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W]

section Product

variable {P : Set V} {Q : Set W}

/-- The pair of two piecewise-linear maps is piecewise linear. -/
theorem IsPL.prodMk {R : Set U} {f : P → Q} {g : P → R} (hf : IsPL f) (hg : IsPL g) :
    IsPL fun x => (⟨(f x, g x), (f x).2, (g x).2⟩ : (Q ×ˢ R : Set (W × U))) := by
  classical
  refine isPL_iff.2 ⟨by have := hf.continuous; have := hg.continuous; fun_prop, fun x => ?_⟩
  obtain ⟨u, hu, A, hA⟩ := (isPL_iff.1 hf).2 x
  obtain ⟨v, hv, B, hB⟩ := (isPL_iff.1 hg).2 x
  refine ⟨u ∩ v, Filter.inter_mem hu hv, Finset.image₂ (fun a b => a.prod b) A B, fun y hy => ?_⟩
  obtain ⟨a, ha, hfa⟩ := hA y hy.1
  obtain ⟨b, hb, hgb⟩ := hB y hy.2
  exact ⟨a.prod b, Finset.mem_image₂_of_mem ha hb, Prod.ext hfa hgb⟩

theorem isPL_prod_fst : IsPL fun z : (P ×ˢ Q : Set (V × W)) => (⟨z.1.1, z.2.1⟩ : P) :=
  isPL_of_affine (by fun_prop) AffineMap.fst fun _ => rfl

theorem isPL_prod_snd : IsPL fun z : (P ×ˢ Q : Set (V × W)) => (⟨z.1.2, z.2.2⟩ : Q) :=
  isPL_of_affine (by fun_prop) AffineMap.snd fun _ => rfl

end Product

/-- On a compact set a piecewise-linear map is a selection among finitely many affine maps. -/
theorem IsPL.exists_finset {P : Set V} {Q : Set W} {f : P → Q} (hf : IsPL f) (hP : IsCompact P) :
    ∃ A : Finset (V →ᵃ[ℝ] W), ∀ x, ∃ a ∈ A, (f x : W) = a x := by
  classical
  have := isCompact_iff_compactSpace.1 hP
  choose u hu A hA using (isPL_iff.1 hf).2
  obtain ⟨t, ht⟩ := isCompact_univ.elim_nhds_subcover u fun x _ => hu x
  refine ⟨t.biUnion A, fun x => ?_⟩
  obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (ht.2 (mem_univ x))
  obtain ⟨a, ha, h⟩ := hA y x hxy
  exact ⟨a, Finset.mem_biUnion.2 ⟨y, hy, ha⟩, h⟩

theorem affineMap_smul_linear_add (a : E →ᵃ[ℝ] U) (x w : E) (t : ℝ) :
    a (x + t • w) = t • a.linear w + a x := by
  rw [add_comm, ← vadd_eq_add, a.map_vadd, map_smul, vadd_eq_add]

/-- An affine map factors through another one if its linear part vanishes where the linear part of
the other one does. -/
theorem exists_eq_comp_of_ker_le {a : E →ᵃ[ℝ] U} {b : E →ᵃ[ℝ] W}
    (h : LinearMap.ker b.linear ≤ LinearMap.ker a.linear) : ∃ c : W →ᵃ[ℝ] U, a = c.comp b := by
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective
    ((LinearMap.ker b.linear).liftQ b.linear le_rfl) (Submodule.ker_liftQ_eq_bot' _ _ rfl)
  let l : W →ₗ[ℝ] U := (LinearMap.ker b.linear).liftQ a.linear h ∘ₗ g
  have hl : ∀ v, l (b.linear v) = a.linear v := fun v => by
    have := LinearMap.congr_fun hg (Submodule.Quotient.mk v)
    simp only [LinearMap.comp_apply, Submodule.liftQ_apply, LinearMap.id_apply] at this
    simp [l, this]
  refine ⟨l.toAffineMap + AffineMap.const ℝ W (a 0 - l (b 0)), ?_⟩
  ext v
  have ha := congrFun a.decomp v
  have hb := congrFun b.decomp v
  simp only [Pi.add_apply] at ha hb
  simp [ha, hb, hl]

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ W]

/-- Two piecewise-linear maps on a convex body such that the second is constant where the first is
are related by finitely many affine maps. -/
theorem exists_finset_of_eq_imp_eq {C : Set E} {Q : Set W} {R : Set U} (hC : Convex ℝ C)
    (hne : (interior C).Nonempty) (hK : IsCompact C) {b : C → Q} {a : C → R} (hb : IsPL b)
    (ha : IsPL a) (hba : ∀ x y, b x = b y → a x = a y) :
    ∃ D : Finset (W →ᵃ[ℝ] U), ∀ x, ∃ d ∈ D, (a x : U) = d (b x) := by
  classical
  obtain ⟨A, hA⟩ := ha.exists_finset hK
  obtain ⟨B, hB⟩ := hb.exists_finset hK
  let φ : (E →ᵃ[ℝ] U) × (E →ᵃ[ℝ] W) → (W →ᵃ[ℝ] U) := fun p =>
    if h : ∃ c : W →ᵃ[ℝ] U, p.1 = c.comp p.2 then h.choose else 0
  refine ⟨(A ×ˢ B).image φ, fun x => ?_⟩
  obtain ⟨hAo, hAd⟩ := PL.isOpen_and_dense_setOf_forall_eq_imp_eq A
  obtain ⟨hBo, hBd⟩ := PL.isOpen_and_dense_setOf_forall_eq_imp_eq B
  -- the maps as maps on the ambient space
  let a' : E → U := Function.extend Subtype.val (fun x : C => (a x : U)) 0
  let b' : E → W := Function.extend Subtype.val (fun x : C => (b x : W)) 0
  have ha' : ∀ x : C, a' x = a x := Subtype.val_injective.extend_apply _ _
  have hb' : ∀ x : C, b' x = b x := Subtype.val_injective.extend_apply _ _
  have hac : ContinuousOn a' C := continuousOn_iff_continuous_domRestrict.2 <|
    (continuous_subtype_val.comp ha.continuous).congr fun x => (ha' x).symm
  have hbc : ContinuousOn b' C := continuousOn_iff_continuous_domRestrict.2 <|
    (continuous_subtype_val.comp hb.continuous).congr fun x => (hb' x).symm
  -- at interior points in general position the claim holds
  have key : ∀ x : C, (x : E) ∈ interior C ∩ ({y | ∀ c ∈ A, ∀ d ∈ A, c y = d y → c = d} ∩
      {y | ∀ c ∈ B, ∀ d ∈ B, c y = d y → c = d}) →
      ∃ d ∈ (A ×ˢ B).image φ, (a x : U) = d (b x) := by
    rintro x ⟨hxC, hxA, hxB⟩
    obtain ⟨α, hα, hax⟩ := hA x
    obtain ⟨β, hβ, hbx⟩ := hB x
    have h1 : ∀ᶠ v in 𝓝 (x : E), a' v = α v := by
      have := PL.eventually_eq_of_selection_of_forall_eq (hac x x.2) A
        (fun v hv => by simpa [ha' ⟨v, hv⟩] using hA ⟨v, hv⟩) (c := α) ((ha' x).trans hax)
        fun d hd h => hxA d hd α hα h
      rwa [nhdsWithin_eq_nhds.2 (mem_interior_iff_mem_nhds.1 hxC)] at this
    have h2 : ∀ᶠ v in 𝓝 (x : E), b' v = β v := by
      have := PL.eventually_eq_of_selection_of_forall_eq (hbc x x.2) B
        (fun v hv => by simpa [hb' ⟨v, hv⟩] using hB ⟨v, hv⟩) (c := β) ((hb' x).trans hbx)
        fun d hd h => hxB d hd β hβ h
      rwa [nhdsWithin_eq_nhds.2 (mem_interior_iff_mem_nhds.1 hxC)] at this
    have hker : LinearMap.ker β.linear ≤ LinearMap.ker α.linear := fun w hw => by
      have hcont : Tendsto (fun t : ℝ => (x : E) + t • w) (𝓝 0) (𝓝 x) := by
        have : Continuous fun t : ℝ => (x : E) + t • w := by fun_prop
        simpa using this.tendsto 0
      obtain ⟨t, ⟨⟨hta, htb⟩, htC⟩, ht⟩ := (((hcont.eventually (h1.and h2)).and
        (hcont.eventually (mem_interior_iff_mem_nhds.1 hxC))).filter_mono
          nhdsWithin_le_nhds |>.and (eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := {0}ᶜ))).exists
      have hbt : b ⟨_, htC⟩ = b x := Subtype.ext <| by
        rw [← hb' ⟨_, htC⟩, hbx, htb, affineMap_smul_linear_add, LinearMap.mem_ker.1 hw, smul_zero,
          zero_add]
      have hat := congrArg Subtype.val (hba _ _ hbt)
      rw [← ha' ⟨_, htC⟩, hax, hta, affineMap_smul_linear_add, add_eq_right] at hat
      exact (smul_eq_zero.1 hat).resolve_left ht
    have hex := exists_eq_comp_of_ker_le hker
    refine ⟨φ (α, β), Finset.mem_image_of_mem _ (Finset.mem_product.2 ⟨hα, hβ⟩), ?_⟩
    have hφ : α = (φ (α, β)).comp β := by
      simp only [φ, dif_pos hex]
      exact hex.choose_spec
    rw [hax, hbx, ← AffineMap.comp_apply, ← hφ]
  -- these points are dense
  have hcl : IsClosed {x : C | ∃ d ∈ (A ×ˢ B).image φ, (a x : U) = d (b x)} := by
    have : {x : C | ∃ d ∈ (A ×ˢ B).image φ, (a x : U) = d (b x)} =
        ⋃ d ∈ ((A ×ˢ B).image φ : Finset _), {x : C | (a x : U) = d (b x)} := by
      ext; simp
    rw [this]
    exact (Finset.finite_toSet _).isClosed_biUnion fun d _ =>
      isClosed_eq (continuous_subtype_val.comp ha.continuous)
        (d.continuous_of_finiteDimensional.comp (continuous_subtype_val.comp hb.continuous))
  refine closure_minimal key hcl (closure_subtype.2 ?_)
  have himage : interior C ∩ ({y | ∀ c ∈ A, ∀ d ∈ A, c y = d y → c = d} ∩
      {y | ∀ c ∈ B, ∀ d ∈ B, c y = d y → c = d}) ⊆
      Subtype.val '' {x : C | (x : E) ∈ interior C ∩ ({y | ∀ c ∈ A, ∀ d ∈ A, c y = d y → c = d} ∩
        {y | ∀ c ∈ B, ∀ d ∈ B, c y = d y → c = d})} :=
    fun y hy => ⟨⟨y, interior_subset hy.1⟩, hy, rfl⟩
  refine closure_mono himage (closure_minimal
    ((hAd.inter_of_isOpen_left hBd hAo).open_subset_closure_inter isOpen_interior)
    isClosed_closure ?_)
  rw [hC.closure_interior_eq_closure_of_nonempty_interior hne]
  exact subset_closure x.2

/-- A map is piecewise linear if its composites with finitely many piecewise-linear maps from convex
bodies, which together are onto, are piecewise linear. -/
theorem isPL_of_forall_comp {ι : Type*} [Finite ι] {C : ι → Set E} {Q : Set W} {R : Set U}
    (hC : ∀ i, Convex ℝ (C i)) (hne : ∀ i, (interior (C i)).Nonempty) (hK : ∀ i, IsCompact (C i))
    {q : ∀ i, C i → Q} (hq : ∀ i, IsPL (q i)) (hsurj : ∀ y, ∃ i x, q i x = y) {h : Q → R}
    (hh : ∀ i, IsPL (h ∘ q i)) : IsPL h := by
  classical
  have := Fintype.ofFinite ι
  have := fun i => isCompact_iff_compactSpace.1 (hK i)
  choose D hD using fun i => exists_finset_of_eq_imp_eq (hC i) (hne i) (hK i) (hq i) (hh i)
    fun x y hxy => congrArg h hxy
  have hcont : Continuous fun z : Σ i, C i => q z.1 z.2 :=
    continuous_sigma fun i => (hq i).continuous
  have hquot : IsQuotientMap fun z : Σ i, C i => q z.1 z.2 :=
    hcont.isClosedMap.isQuotientMap hcont fun y => let ⟨i, x, hx⟩ := hsurj y; ⟨⟨i, x⟩, hx⟩
  refine isPL_iff.2 ⟨hquot.continuous_iff.2 (continuous_sigma fun i => (hh i).continuous),
    fun y => ⟨univ, univ_mem, Finset.univ.biUnion D, fun y _ => ?_⟩⟩
  obtain ⟨i, x, rfl⟩ := hsurj y
  obtain ⟨d, hd, h⟩ := hD i x
  exact ⟨d, Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, hd⟩, h⟩

/-- The standard simplex is the image of a convex body under a piecewise-linear map. -/
theorem exists_isPL_onto_stdSimplex (n : ℕ) :
    ∃ C : Set (Fin n → ℝ), Convex ℝ C ∧ (interior C).Nonempty ∧ IsCompact C ∧
      ∃ e : C → stdSimplex ℝ (Fin (n + 1)), IsPL e ∧ Function.Surjective e := by
  obtain ⟨b⟩ := AffineBasis.exists_affineBasis_of_finiteDimensional (ι := Fin (n + 1)) (k := ℝ)
    (P := Fin n → ℝ) (by simp)
  have hmem : ∀ x ∈ convexHull ℝ (range b), b.coords x ∈ stdSimplex ℝ (Fin (n + 1)) :=
    fun x hx => ⟨fun i => by
      rw [b.convexHull_eq_nonneg_coord] at hx
      exact hx i, b.sum_coord_apply_eq_one x⟩
  refine ⟨convexHull ℝ (range b), convex_convexHull ℝ _,
    ⟨_, b.centroid_mem_interior_convexHull⟩, (finite_range b).isCompact_convexHull ℝ,
    fun x => ⟨b.coords x, hmem x x.2⟩, isPL_of_affine ?_ b.coords fun _ => rfl, fun y => ?_⟩
  · exact (b.coords.continuous_of_finiteDimensional.comp continuous_subtype_val).subtype_mk _
  · have hy : ∀ i, b.coord i (Finset.univ.affineCombination ℝ b y) = y i := fun i =>
      b.coord_apply_combination_of_mem (Finset.mem_univ i) y.2.2
    refine ⟨⟨Finset.univ.affineCombination ℝ b y, ?_⟩, Subtype.ext (funext hy)⟩
    rw [b.convexHull_eq_nonneg_coord]
    exact fun i => (hy i).symm ▸ y.2.1 i

/-- A compact set that is locally a cube is covered by finitely many piecewise-linear images of
cubes. -/
theorem exists_finite_cover {k : ℕ} {P : Set V} (hP : IsCompact P)
    (h : ∀ x ∈ P, IsLocallyCube k P x) :
    ∃ t : Finset P, ∃ e : P → cube k → P, (∀ x, IsPL (e x)) ∧ ∀ y, ∃ x ∈ t, ∃ z, e x z = y := by
  have := isCompact_iff_compactSpace.1 hP
  choose B hB hBx e using fun x : P => h x x.2
  obtain ⟨t, ht⟩ := isCompact_univ.elim_nhds_subcover (fun x => Subtype.val ⁻¹' B x)
    fun x _ => preimage_coe_mem_nhds_subtype.2 (hBx x)
  refine ⟨t, fun x => inclusion (hB x) ∘ (e x).some.symm,
    fun x => (isPL_inclusion (hB x)).comp (e x).some.symm.isPL, fun y => ?_⟩
  obtain ⟨x, hx, hy⟩ := mem_iUnion₂.1 (ht.2 (mem_univ y))
  exact ⟨x, hx, (e x).some ⟨y, hy⟩, by simp⟩

/-- A map is piecewise linear if its composite with a piecewise-linear map onto the source is, from
the product of a standard simplex and a compact set that is locally a cube. -/
theorem isPL_of_comp {n k : ℕ} {P : Set V} {Q : Set W} {R : Set U} (hP : IsCompact P)
    (hl : ∀ x ∈ P, IsLocallyCube k P x) {q : (stdSimplex ℝ (Fin (n + 1)) ×ˢ P : Set _) → Q}
    (hq : IsPL q) (hs : Function.Surjective q) {h : Q → R} (hh : IsPL (h ∘ q)) : IsPL h := by
  obtain ⟨C, hC, hne, hK, e, he, hes⟩ := exists_isPL_onto_stdSimplex n
  obtain ⟨t, d, hd, hds⟩ := exists_finite_cover hP hl
  have hcube : (interior (cube k)).Nonempty := by
    rw [cube, ← pi_univ_Icc, interior_pi_set finite_univ]
    exact univ_pi_nonempty_iff.2 fun i => by simp
  have hp (x) := (he.comp (isPL_prod_fst (Q := cube k))).prodMk ((hd x).comp isPL_prod_snd)
  refine isPL_of_forall_comp (ι := t) (C := fun _ => C ×ˢ cube k)
    (fun _ => hC.prod (convex_Icc 0 1)) (fun _ => ?_) (fun _ => hK.prod isCompact_Icc)
    (fun x => hq.comp (hp x)) (fun w => ?_) fun x => hh.comp (hp x)
  · rw [interior_prod_eq]
    exact hne.prod hcube
  · obtain ⟨⟨⟨u, y⟩, hu, hy⟩, rfl⟩ := hs w
    obtain ⟨c, hc⟩ := hes ⟨u, hu⟩
    obtain ⟨x, hx, z, hz⟩ := hds ⟨y, hy⟩
    exact ⟨⟨x, hx⟩, ⟨(c, z), c.2, z.2⟩, congrArg q (Subtype.ext (Prod.ext (congrArg Subtype.val hc)
      (congrArg Subtype.val hz)))⟩

/-- A family of maps over a standard simplex is piecewise linear if its composite with a
piecewise-linear map from a compact set that is locally a cube onto the source is. -/
theorem isPL_of_comp_prodMap {n k : ℕ} {P : Set V} {Q : Set W} {R : Set U} (hP : IsCompact P)
    (hl : ∀ x ∈ P, IsLocallyCube k P x) {q : P → Q} (hq : IsPL q) (hs : Function.Surjective q)
    {h : (stdSimplex ℝ (Fin (n + 1)) ×ˢ Q : Set _) → R}
    (hh : IsPL fun z : (stdSimplex ℝ (Fin (n + 1)) ×ˢ P : Set _) =>
      h ⟨(z.1.1, q ⟨z.1.2, z.2.2⟩), z.2.1, (q ⟨z.1.2, z.2.2⟩).2⟩) : IsPL h :=
  isPL_of_comp hP hl (isPL_prod_fst.prodMk (hq.comp isPL_prod_snd)) (fun w => by
    obtain ⟨y, hy⟩ := hs ⟨w.1.2, w.2.2⟩
    exact ⟨⟨(w.1.1, y), w.2.1, y.2⟩, Subtype.ext (Prod.ext rfl (congrArg Subtype.val hy))⟩) hh

end PLBlob
