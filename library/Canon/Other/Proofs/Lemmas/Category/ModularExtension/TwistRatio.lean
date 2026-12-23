import Canon.Other.Proofs.Category.Modular.CentralCharge
import Canon.Other.Proofs.Lemmas.Category.Modular.Balancing
import Canon.Other.Proofs.Lemmas.Category.ModularExtension.OddSector
import Canon.Other.Proofs.Lemmas.Category.ModularExtension.StackingCharge

/-!
# Comparing the Gauss sums of two minimal modular extensions

Non-negative integers between the odd simple classes of two minimal modular extensions that
intertwine the actions of `B` and relate the twists by a factor `θ`, as a local module in the odd
sector does, show that the central charges differ by `θ`: the dimensions are, up to a factor, the
only non-negative common eigenvector of the action of `B` on an odd sector.
-/

open CategoryTheory MonoidalCategory Limits

namespace Canon

universe v u

/-- A matrix with positive entries has, for the eigenvalue of a positive eigenvector, no other
non-negative eigenvector up to a factor. -/
theorem exists_eq_mul_of_pos_matrix {ι : Type*} [Fintype ι] (K : ι → ι → ℝ)
    (hK : ∀ i j, 0 < K i j) {d v : ι → ℝ} (hd : ∀ i, 0 < d i) (hv : ∀ i, 0 ≤ v i) {l : ℝ}
    (hdK : ∀ i, ∑ j, K i j * d j = l * d i) (hvK : ∀ i, ∑ j, K i j * v j = l * v i) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ i, v i = c * d i := by
  rcases isEmpty_or_nonempty ι with h | h
  · exact ⟨0, le_rfl, fun i => isEmptyElim i⟩
  obtain ⟨i₀, -, hi₀⟩ :=
      Finset.exists_min_image Finset.univ (fun i => v i / d i) Finset.univ_nonempty
  set c := v i₀ / d i₀ with hc
  have hw : ∀ j, 0 ≤ v j - c * d j := fun j =>
    sub_nonneg.2 ((le_div_iff₀ (hd j)).1 (hi₀ j (Finset.mem_univ j)))
  have h0 : ∑ j, K i₀ j * (v j - c * d j) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, hvK, mul_left_comm _ c, ← Finset.mul_sum, hdK]
    rw [hc]
    field_simp [(hd i₀).ne']
    ring
  refine ⟨c, div_nonneg (hv i₀) (hd i₀).le, fun j => ?_⟩
  have := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => mul_nonneg (hK i₀ j).le (hw j)).1 h0 j
    (Finset.mem_univ j)
  exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left (hK i₀ j).ne')

variable {B : Type u} [Category.{v} B] [Abelian B] [Linear ℂ B] [MonoidalCategory B]
  [BraidedCategory B] [MonoidalPreadditive B] [MonoidalLinear ℂ B] [RigidCategory B]
  [IsFusionCategory ℂ B]

namespace MinimalModularExtension

variable (M : MinimalModularExtension B)

/-- The real dimension of a simple class of an extension. -/
noncomputable def dimension (s : SimpleClass M.carrier) : ℝ :=
  letI := M.ribbon
  (qdim ℂ s.rep).re

variable {f : B}

/-- The action of a simple object of `B` does not leave the odd sector or the image of `B`. -/
theorem essImage_iff_of_multiplicity_ne_zero (hf : IsFermion f) (hfc : muegerCentre B f)
    (hall : ∀ X : B, Simple X → muegerCentre B X → Nonempty (X ≅ 𝟙_ B) ∨ Nonempty (X ≅ f))
    (hpos : letI := M.ribbon; HasPositiveDimensions M.carrier) (b : B) (x y : SimpleClass M.carrier)
    (h : multiplicity ℂ (M.incl.obj b ⊗ y.rep) x ≠ 0) :
    M.incl.essImage x.rep ↔ M.incl.essImage y.rep := by
  let := M.ribbon
  have : Finite (SimpleClass M.carrier) := IsMultifusionCategory.finite_simpleClass (k := ℂ)
  have := IsMultifusionCategory.toIsSemisimpleCategory ℂ (C := M.carrier)
  rw [multiplicity_eq_finrank_hom, ← pos_iff_ne_zero,
    Module.finrank_pos_iff_exists_ne_zero] at h
  obtain ⟨g, hg⟩ := h
  have := mono_of_nonzero_from_simple hg
  obtain ⟨r, hr⟩ := exists_retraction_of_simple g
  have hc := (M.essImage_iff_centralizes hfc hall _).1 (M.incl.obj_mem_essImage b)
  rw [M.essImage_iff_centralizes hfc hall, M.essImage_iff_centralizes hfc hall]
  refine ⟨fun hx => by_contra fun hy => ?_, fun hy =>
    (Centralizes.of_retract_right ⟨g, r, hr⟩ (hc.symm.tensor_right hy.symm)).symm⟩
  -- the sum of `+1` and `-1` is `-1` on the product, so on `x`, which centralizes
  set F := M.incl.obj f
  have hn : (β_ F (M.incl.obj b ⊗ y.rep)).hom ≫ (β_ (M.incl.obj b ⊗ y.rep) F).hom = -𝟙 _ := by
    have hy' : (β_ F y.rep).hom ≫ (β_ y.rep F).hom = -𝟙 _ := by
      rw [← cancel_mono (β_ F y.rep).hom, Category.assoc,
        M.monodromy_eq_neg_of_not_centralizes hf hpos hy]
      simp [F]
    have h' := monodromy_tensor_right F (M.incl.obj b) y.rep
    rw [← cancel_epi (α_ F (M.incl.obj b) y.rep).hom,
      ← cancel_mono (α_ F (M.incl.obj b) y.rep).inv]
    simp only [Category.assoc] at h' ⊢
    rw [h', hy', show M.incl.obj b ◁ (-𝟙 (F ⊗ y.rep)) = -𝟙 _ from
      ((tensorLeft _).map_neg).trans (by simp)]
    simp only [Preadditive.neg_comp, Preadditive.comp_neg, Category.id_comp, Iso.hom_inv_id,
      Iso.hom_inv_id_assoc, ← comp_whiskerRight]
    rw [show (β_ F (M.incl.obj b)).hom ≫ (β_ (M.incl.obj b) F).hom = 𝟙 _ from hc.symm]
    simp
  have hx' : F ◁ g = -(F ◁ g) := by
    have h1 := Centralizes.whiskerLeft_comp_monodromy F g
    rw [hn, ← Category.assoc (β_ F x.rep).hom,
      show (β_ F x.rep).hom ≫ (β_ x.rep F).hom = 𝟙 _ from hx.symm] at h1
    simpa using h1.symm
  have h2 : F ◁ g = 0 := by
    have : (2 : ℂ) • (F ◁ g) = 0 := by rw [two_smul]; nth_rw 2 [hx']; simp
    exact (smul_eq_zero.1 this).resolve_left two_ne_zero
  have h3 : (qdim ℂ F * qdim ℂ x.rep) = 0 := by
    have : 𝟙 (F ⊗ x.rep) = 0 := by
      rw [← MonoidalCategory.whiskerLeft_id, ← hr, MonoidalCategory.whiskerLeft_comp, h2, zero_comp]
    rw [← qdim_tensor, qdim, ← catTrace_id, this, ← zero_smul ℂ (𝟙 (F ⊗ x.rep)),
      catTrace_eq_smul_qdim]
    simp
  have := hf.simple
  have hfM := M.isFermion_incl_obj hf (finrank_endomorphism_simple_eq_one ℂ f)
  rw [hfM.qdim_eq_one hpos, one_mul] at h3
  exact qdim_simple_ne_zero x.rep h3

omit [MonoidalPreadditive B] [MonoidalLinear ℂ B] [RigidCategory B] [IsFusionCategory ℂ B] in
/-- The dimensions of the odd sector are an eigenvector of the action of `B`, from either side. -/
theorem sum_multiplicity_dimension (hpos : letI := M.ribbon; HasPositiveDimensions M.carrier)
    [Finite (SimpleClass M.carrier)] (b : B) (x : SimpleClass M.carrier) :
    letI := M.ribbon
    (∑ y, (multiplicity ℂ (M.incl.obj b ⊗ y.rep) x : ℝ) * M.dimension y =
      (qdim ℂ (M.incl.obj b)).re * M.dimension x) ∧
    ∑ y, (multiplicity ℂ (M.incl.obj b ⊗ x.rep) y : ℝ) * M.dimension y =
      (qdim ℂ (M.incl.obj b)).re * M.dimension x := by
  let := M.ribbon
  have := IsMultifusionCategory.toIsSemisimpleCategory ℂ (C := M.carrier)
  have him : ∀ y : SimpleClass M.carrier, (qdim ℂ y.rep).im = 0 := fun y => by
    obtain ⟨r, -, he⟩ := hpos.exists_qdim_eq y.rep
    simp [he]
  refine ⟨?_, ?_⟩
  · have h := congrArg Complex.re (sum_qdim_mul_multiplicity (k := ℂ) (M.incl.obj b) x)
    simp only [Complex.re_sum, Complex.mul_re, Complex.natCast_re, Complex.natCast_im, him,
      mul_zero, zero_mul, sub_zero] at h
    rw [dimension, mul_comm, ← h]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [multiplicity_congr ℂ (β_ (M.incl.obj b) y.rep), mul_comm, dimension]
  · have h := congrArg Complex.re (qdim_eq_sum_multiplicity (k := ℂ) (M.incl.obj b ⊗ x.rep))
    rw [qdim_tensor] at h
    simp only [Complex.re_sum, Complex.mul_re, Complex.natCast_re, Complex.natCast_im, him,
      mul_zero, sub_zero] at h
    simp only [dimension]
    exact h.symm

open scoped Classical in
/-- The odd sector alone has the Gauss sum and half the dimension of the extension. -/
theorem sum_odd (hf : IsFermion f) (hfc : muegerCentre B f)
    (hall : ∀ X : B, Simple X → muegerCentre B X → Nonempty (X ≅ 𝟙_ B) ∨ Nonempty (X ≅ f))
    (hpos : letI := M.ribbon; HasPositiveDimensions M.carrier)
    [Finite (SimpleClass M.carrier)] :
    letI := M.ribbon
    (∑ s : SimpleClass M.carrier, (if M.incl.essImage s.rep then 0 else
        twistScalar ℂ s.rep * qdim ℂ s.rep ^ 2)) = gaussSum ℂ M.carrier ∧
      (∑ s : SimpleClass M.carrier, (if M.incl.essImage s.rep then 0 else qdim ℂ s.rep ^ 2)) =
        sphericalDim ℂ M.carrier / 2 := by
  let := M.ribbon
  have := hf.simple
  have hfM := M.isFermion_incl_obj hf (finrank_endomorphism_simple_eq_one ℂ f)
  have := hfM.simple
  set F := M.incl.obj f
  have hind : ∀ s : SimpleClass M.carrier,
      (if M.incl.essImage s.rep then (0 : ℂ) else qdim ℂ s.rep) =
        (qdim ℂ s.rep - hopfLinkScalar ℂ s.rep F) / 2 := fun s => by
    split_ifs with h
    · rw [hopfLinkScalar_of_centralizes ℂ ((M.essImage_iff_centralizes hfc hall _).1 h),
        hfM.qdim_eq_one hpos, mul_one, sub_self, zero_div]
    · rw [(hfM.hopfLinkScalar_eq_or s.rep).resolve_left fun e =>
        h ((M.essImage_iff_centralizes hfc hall _).2
          (hfM.centralizes_of_hopfLinkScalar_eq hpos s.rep e))]
      ring
  refine ⟨?_, ?_⟩
  · calc _ = ∑ s : SimpleClass M.carrier, (twistScalar ℂ s.rep * qdim ℂ s.rep ^ 2 -
          twistScalar ℂ s.rep * qdim ℂ s.rep * hopfLinkScalar ℂ s.rep F) / 2 :=
          Finset.sum_congr rfl fun s _ => by
            have h' := hind s
            split_ifs with h
            · rw [if_pos h] at h'
              linear_combination (twistScalar ℂ s.rep * qdim ℂ s.rep) * h'
            · rw [if_neg h] at h'
              linear_combination (twistScalar ℂ s.rep * qdim ℂ s.rep) * h' 
      _ = _ := by
          rw [← Finset.sum_div, Finset.sum_sub_distrib,
            hfM.sum_twist_qdim_mul_hopfLinkScalar hpos, gaussSum]
          ring
  · calc _ = ∑ s : SimpleClass M.carrier, (qdim ℂ s.rep ^ 2 -
          qdim ℂ s.rep * hopfLinkScalar ℂ s.rep F) / 2 :=
          Finset.sum_congr rfl fun s _ => by
            have h' := hind s
            split_ifs with h
            · rw [if_pos h] at h'
              linear_combination qdim ℂ s.rep * h'
            · rw [if_neg h] at h'
              linear_combination qdim ℂ s.rep * h' 
      _ = _ := by
          rw [← Finset.sum_div, Finset.sum_sub_distrib,
            hfM.sum_qdim_mul_hopfLinkScalar hpos M.isModular.isUnit_sMatrix, sphericalDim]
          ring

/-- The dimension of an extension is twice that of the image of `B`. -/
theorem sphericalDim_eq_two_mul_sum (hf : IsFermion f) (hfc : muegerCentre B f)
    (hall : ∀ X : B, Simple X → muegerCentre B X → Nonempty (X ≅ 𝟙_ B) ∨ Nonempty (X ≅ f))
    (hpos : letI := M.ribbon; HasPositiveDimensions M.carrier)
    [Finite (SimpleClass M.carrier)] [Fintype (SimpleClass B)] :
    letI := M.ribbon
    sphericalDim ℂ M.carrier = 2 * ∑ b : SimpleClass B, qdim ℂ (M.incl.obj b.rep) ^ 2 := by
  let := M.ribbon
  classical
  have h := (M.sum_odd hf hfc hall hpos).2
  have hs : ∀ b : SimpleClass B, Simple (M.incl.obj b.rep) := fun b => M.simple_obj_incl b.rep
  have he : ∑ b : SimpleClass B, qdim ℂ (M.incl.obj b.rep) ^ 2 =
      ∑ s : SimpleClass M.carrier, if M.incl.essImage s.rep then qdim ℂ s.rep ^ 2 else 0 := by
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun b _ => haveI := hs b; SimpleClass.mk (M.incl.obj b.rep))
      (fun b _ => ?_) (fun b _ b' _ hbb => ?_) (fun s hs' => ?_) (fun b _ => ?_)
    · have := hs b
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, b.rep,
        (SimpleClass.rep_mk (M.incl.obj b.rep)).map Iso.symm⟩
    · have := hs b
      have := hs b'
      obtain ⟨e⟩ := SimpleClass.mk_eq_mk_iff.1 hbb
      rw [← SimpleClass.mk_rep b, ← SimpleClass.mk_rep b']
      exact SimpleClass.mk_eq_mk_iff.2 ⟨M.incl.preimageIso e⟩
    · obtain ⟨Z, ⟨e⟩⟩ := (Finset.mem_filter.1 hs').2
      have := IsMultifusionCategory.toIsSemisimpleCategory ℂ (C := B)
      have : Simple Z := by
        refine GrothendieckRing.simple_of_finrank_end_eq_one ℂ ?_
        rw [(LinearEquiv.ofBijective (M.incl.mapLinearMap ℂ)
          ⟨M.incl.map_injective,
              M.incl.map_surjective⟩).finrank_eq, HomFinrank.finrank_hom_congr e e]
        exact finrank_endomorphism_simple_eq_one ℂ s.rep
      refine ⟨SimpleClass.mk Z, Finset.mem_univ _, ?_⟩
      have := hs (SimpleClass.mk Z)
      conv_rhs => rw [← SimpleClass.mk_rep s]
      obtain ⟨i⟩ := SimpleClass.rep_mk Z
      exact SimpleClass.mk_eq_mk_iff.2 ⟨M.incl.mapIso i ≪≫ e⟩
    · have := hs b
      rw [qdim_congr (SimpleClass.rep_mk (M.incl.obj b.rep)).some]
  have hsplit : sphericalDim ℂ M.carrier =
      (∑ s : SimpleClass M.carrier, if M.incl.essImage s.rep then qdim ℂ s.rep ^ 2 else 0) +
        ∑ s : SimpleClass M.carrier, if M.incl.essImage s.rep then 0 else qdim ℂ s.rep ^ 2 := by
    rw [← Finset.sum_add_distrib, sphericalDim]
    exact Finset.sum_congr rfl fun s _ => by split_ifs <;> simp
  linear_combination 2 * hsplit + 2 * h - 2 * he

/-- A non-negative common eigenvector on the odd sector of the action of every simple object of
`B`, for the dimensions of these objects, is a multiple of the dimensions. -/
theorem exists_eq_mul_dimension (hf : IsFermion f) (hfc : muegerCentre B f)
    (hall : ∀ X : B, Simple X → muegerCentre B X → Nonempty (X ≅ 𝟙_ B) ∨ Nonempty (X ≅ f))
    (hpos : letI := M.ribbon; HasPositiveDimensions M.carrier)
    [Finite (SimpleClass M.carrier)] {v : SimpleClass M.carrier → ℝ} (hv : ∀ x, 0 ≤ v x)
    (heig : letI := M.ribbon; ∀ (b : SimpleClass B) (x : SimpleClass M.carrier),
      ∑ y, (multiplicity ℂ (M.incl.obj b.rep ⊗ y.rep) x : ℝ) * v y =
        (qdim ℂ (M.incl.obj b.rep)).re * v x) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ x, ¬ M.incl.essImage x.rep → v x = c * M.dimension x := by
  let := M.ribbon
  classical
  have : Finite (SimpleClass B) := IsMultifusionCategory.finite_simpleClass (k := ℂ)
  let := Fintype.ofFinite (SimpleClass B)
  have := IsMultifusionCategory.toIsSemisimpleCategory ℂ (C := M.carrier)
  let O := {x : SimpleClass M.carrier // ¬ M.incl.essImage x.rep}
  let K : O → O → ℝ := fun x y =>
    ∑ b : SimpleClass B, (multiplicity ℂ (M.incl.obj b.rep ⊗ y.1.rep) x.1 : ℝ)
  have hK : ∀ x y, 0 < K x y := fun x y => by
    obtain ⟨Z, hZ, g, hg⟩ := M.exists_hom_tensor_ne_zero hf hfc hall hpos x.2 y.2
    refine Finset.sum_pos' (fun b _ => Nat.cast_nonneg _) ⟨SimpleClass.mk Z, Finset.mem_univ _, ?_⟩
    obtain ⟨e⟩ := SimpleClass.rep_mk Z
    rw [Nat.cast_pos, multiplicity_eq_finrank_hom, Module.finrank_pos_iff_exists_ne_zero]
    refine ⟨g ≫ (M.incl.mapIso e).inv ▷ y.1.rep, fun h => hg ?_⟩
    have h' := congrArg (· ≫ (M.incl.mapIso e).hom ▷ y.1.rep) h
    simpa [← comp_whiskerRight, ← Functor.map_comp] using h'
  have key : ∀ (w : SimpleClass M.carrier → ℝ),
      (∀ (b : SimpleClass B) (x : SimpleClass M.carrier),
        ∑ y, (multiplicity ℂ (M.incl.obj b.rep ⊗ y.rep) x : ℝ) * w y =
          (qdim ℂ (M.incl.obj b.rep)).re * w x) →
      ∀ x : O, ∑ y : O, K x y * w y.1 =
        (∑ b : SimpleClass B, (qdim ℂ (M.incl.obj b.rep)).re) * w x.1 := fun w hw x => by
    simp only [K, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← hw b x.1, ← Finset.sum_subtype (Finset.univ.filter fun y => ¬ M.incl.essImage y.rep)
      (by simp) fun y => (multiplicity ℂ (M.incl.obj b.rep ⊗ y.rep) x.1 : ℝ) * w y]
    refine Finset.sum_filter_of_ne fun y _ hy hyi => x.2 ?_
    exact (M.essImage_iff_of_multiplicity_ne_zero hf hfc hall hpos b.rep x.1 y
      (Nat.cast_ne_zero.1 (left_ne_zero_of_mul hy))).2 hyi
  obtain ⟨c, hc, h⟩ := exists_eq_mul_of_pos_matrix K hK (d := fun x => M.dimension x.1)
    (v := fun x => v x.1) (fun x => by
      obtain ⟨r, hr, he⟩ := hpos.exists_qdim_eq x.1.rep
      simp [dimension, he, hr]) (fun x => hv x.1)
    (key _ fun b x => (M.sum_multiplicity_dimension hpos b.rep x).1) (key _ heig)
  exact ⟨c, hc, fun x hx => h ⟨x, hx⟩⟩

/-- Intertwining numbers between the odd sectors of two extensions that shift twists by `θ` show
that their central charges differ by `θ`. -/
theorem multiplicativeCentralCharge_eq_of_twist_ratio (M M' : MinimalModularExtension B)
    (hf : IsFermion f) (hfc : muegerCentre B f)
    (hall : ∀ X : B, Simple X → muegerCentre B X → Nonempty (X ≅ 𝟙_ B) ∨ Nonempty (X ≅ f))
    (hM : letI := M.ribbon; HasPositiveDimensions M.carrier)
    (hM' : letI := M'.ribbon; HasPositiveDimensions M'.carrier)
    [Fintype (SimpleClass B)] [Finite (SimpleClass M.carrier)] [Finite (SimpleClass M'.carrier)]
    (N : SimpleClass M'.carrier → SimpleClass M.carrier → ℕ) (hne : ∃ x m, N x m ≠ 0)
    (θ : ℂ)
    (hsupp : letI := M.ribbon; letI := M'.ribbon; ∀ x m, N x m ≠ 0 →
      ¬ M'.incl.essImage x.rep ∧ ¬ M.incl.essImage m.rep ∧
        twistScalar ℂ x.rep = θ * twistScalar ℂ m.rep)
    (hint : ∀ (b : SimpleClass B) x m,
      ∑ x', multiplicity ℂ (M'.incl.obj b.rep ⊗ x'.rep) x * N x' m =
        ∑ m', N x m' * multiplicity ℂ (M.incl.obj b.rep ⊗ m'.rep) m) :
    letI := M.ribbon; letI := M'.ribbon
    multiplicativeCentralCharge M'.carrier = θ * multiplicativeCentralCharge M.carrier := by
  let := M.ribbon
  let := M'.ribbon
  classical
  let v : SimpleClass M'.carrier → ℝ := fun x => ∑ m, (N x m : ℝ) * M.dimension m
  let w : SimpleClass M.carrier → ℝ := fun m => ∑ x, (N x m : ℝ) * M'.dimension x
  have hd : ∀ m, 0 < M.dimension m := fun m => by
    obtain ⟨r, hr, he⟩ := hM.exists_qdim_eq m.rep
    simp [dimension, he, hr]
  have hd' : ∀ x, 0 < M'.dimension x := fun x => by
    obtain ⟨r, hr, he⟩ := hM'.exists_qdim_eq x.rep
    simp [dimension, he, hr]
  -- the intertwining, applied to the dimensions of either side
  have hint' : ∀ (b : SimpleClass B) x m,
      ∑ y, (multiplicity ℂ (M'.incl.obj b.rep ⊗ y.rep) x : ℝ) * (N y m : ℝ) =
        ∑ n, (N x n : ℝ) * (multiplicity ℂ (M.incl.obj b.rep ⊗ n.rep) m : ℝ) := fun b x m => by
    exact_mod_cast hint b x m
  have hv : ∀ (b : SimpleClass B) x,
      ∑ y, (multiplicity ℂ (M'.incl.obj b.rep ⊗ y.rep) x : ℝ) * v y =
        (qdim ℂ (M.incl.obj b.rep)).re * v x := fun b x => by
    calc _ = ∑ m, (∑ y, (multiplicity ℂ (M'.incl.obj b.rep ⊗ y.rep) x : ℝ) * (N y m : ℝ)) *
          M.dimension m := by
          simp only [v, Finset.mul_sum, Finset.sum_mul, mul_assoc]
          exact Finset.sum_comm
      _ = ∑ n, (N x n : ℝ) *
          ∑ m, (multiplicity ℂ (M.incl.obj b.rep ⊗ n.rep) m : ℝ) * M.dimension m := by
          simp only [hint', Finset.sum_mul, Finset.mul_sum, mul_assoc]
          exact Finset.sum_comm
      _ = _ := by
          simp only [(M.sum_multiplicity_dimension hM b.rep _).2, v, Finset.mul_sum]
          exact Finset.sum_congr rfl fun m' _ => by ring
  have hw : ∀ (b : SimpleClass B) m,
      ∑ n, (multiplicity ℂ (M.incl.obj b.rep ⊗ n.rep) m : ℝ) * w n =
        (qdim ℂ (M'.incl.obj b.rep)).re * w m := fun b m => by
    calc _ = ∑ x, (∑ n, (N x n : ℝ) * (multiplicity ℂ (M.incl.obj b.rep ⊗ n.rep) m : ℝ)) *
          M'.dimension x := by
          simp only [w, Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun n _ => by ring
      _ = ∑ y, (N y m : ℝ) *
          ∑ x, (multiplicity ℂ (M'.incl.obj b.rep ⊗ y.rep) x : ℝ) * M'.dimension x := by
          simp only [← hint', Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun n _ => by ring
      _ = _ := by
          simp only [(M'.sum_multiplicity_dimension hM' b.rep _).2, w, Finset.mul_sum]
          exact Finset.sum_congr rfl fun m' _ => by ring
  obtain ⟨x₀, m₀, h₀⟩ := hne
  have hv0 : 0 < ∑ x, M'.dimension x * v x :=
    Finset.sum_pos' (fun x _ => mul_nonneg (hd' x).le
      (Finset.sum_nonneg fun m _ => mul_nonneg (Nat.cast_nonneg _) (hd m).le))
      ⟨x₀, Finset.mem_univ _, mul_pos (hd' x₀) (Finset.sum_pos' (fun m _ =>
        mul_nonneg (Nat.cast_nonneg _) (hd m).le) ⟨m₀, Finset.mem_univ _,
          mul_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero h₀)) (hd m₀)⟩)⟩
  -- so the dimensions of the objects of `B` agree in the two extensions
  have hb : ∀ b : SimpleClass B, (qdim ℂ (M.incl.obj b.rep)).re =
      (qdim ℂ (M'.incl.obj b.rep)).re := fun b => by
    refine mul_right_cancel₀ hv0.ne' ?_
    calc _ = ∑ x, M'.dimension x * ((qdim ℂ (M.incl.obj b.rep)).re * v x) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring
      _ = ∑ y, v y * ∑ x, (multiplicity ℂ (M'.incl.obj b.rep ⊗ y.rep) x : ℝ) *
          M'.dimension x := by
          simp only [← hv, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun n _ => by ring
      _ = _ := by
          simp only [(M'.sum_multiplicity_dimension hM' b.rep _).2, Finset.mul_sum]
          exact Finset.sum_congr rfl fun x _ => by ring
  obtain ⟨c, hc, hcv⟩ := M'.exists_eq_mul_dimension hf hfc hall hM' (v := v)
    (fun x => Finset.sum_nonneg fun m _ => mul_nonneg (Nat.cast_nonneg _) (hd m).le)
    (fun b x => by rw [hv, hb])
  obtain ⟨c', hc', hcw⟩ := M.exists_eq_mul_dimension hf hfc hall hM (v := w)
    (fun m => Finset.sum_nonneg fun x _ => mul_nonneg (Nat.cast_nonneg _) (hd' x).le)
    (fun b m => by rw [hw, hb])
  obtain ⟨hτ, hD⟩ := M.sum_odd hf hfc hall hM
  obtain ⟨hτ', hD'⟩ := M'.sum_odd hf hfc hall hM'
  have hq : ∀ m : SimpleClass M.carrier, qdim ℂ m.rep = (M.dimension m : ℂ) := fun m => by
    obtain ⟨r, -, he⟩ := hM.exists_qdim_eq m.rep
    simp [dimension, he]
  have hq' : ∀ x : SimpleClass M'.carrier, qdim ℂ x.rep = (M'.dimension x : ℂ) := fun x => by
    obtain ⟨r, -, he⟩ := hM'.exists_qdim_eq x.rep
    simp [dimension, he]
  -- weighted double sums, summed first over `m` or first over `x`
  have double : ∀ (a : SimpleClass M'.carrier → ℂ) (a' : SimpleClass M.carrier → ℂ) (z : ℂ),
      (∀ x m, N x m ≠ 0 → a x = z * a' m) →
      (c : ℂ) * ∑ x, (if M'.incl.essImage x.rep then 0 else a x * qdim ℂ x.rep ^ 2) =
        z * ((c' : ℂ) * ∑ m, (if M.incl.essImage m.rep then 0 else a' m * qdim ℂ m.rep ^ 2)) :=
      fun a a' z ha => by
    calc _ = ∑ x, a x * qdim ℂ x.rep * (v x : ℂ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          split_ifs with h
          · rw [show v x = 0 from Finset.sum_eq_zero fun m _ => by
              rw [not_not.1 fun h' => (hsupp x m h').1 h, Nat.cast_zero, zero_mul]]
            simp
          · rw [hcv x h, hq' x]; push_cast; ring
      _ = ∑ x, ∑ m, z * (a' m * qdim ℂ m.rep * ((N x m : ℂ) * qdim ℂ x.rep)) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          simp only [v]
          push_cast
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ => ?_
          by_cases h : N x m = 0
          · simp [h]
          · rw [ha x m h, hq m]; ring
      _ = _ := by
          rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [← Finset.mul_sum, ← Finset.mul_sum]
          congr 1
          rw [show ∑ x, (N x m : ℂ) * qdim ℂ x.rep = ((w m : ℝ) : ℂ) from by simp [w, hq']]
          split_ifs with h
          · rw [show w m = 0 from Finset.sum_eq_zero fun x _ => by
              rw [not_not.1 fun h' => (hsupp x m h').2.1 h, Nat.cast_zero, zero_mul]]
            simp
          · rw [hcw m h, hq m]; push_cast; ring
  have h1 := double (fun x => twistScalar ℂ x.rep) (fun m => twistScalar ℂ m.rep) θ
    fun x m h => (hsupp x m h).2.2
  have h2 := double 1 1 1 fun _ _ _ => (one_mul _).symm
  simp only [Pi.one_apply, one_mul, hD, hD'] at h2
  rw [hτ, hτ'] at h1
  have hcpos : 0 < c := by
    refine hc.lt_of_ne fun h => hv0.ne' (Finset.sum_eq_zero fun x _ => ?_)
    by_cases hx : M'.incl.essImage x.rep
    · rw [show v x = 0 from Finset.sum_eq_zero fun m _ => by
        rw [not_not.1 fun h' => (hsupp x m h').1 hx, Nat.cast_zero, zero_mul], mul_zero]
    · rw [hcv x hx, ← h, zero_mul, mul_zero]
  -- both dimensions are twice that of `B`
  obtain ⟨r, hr, her⟩ := hM.exists_sphericalDim_eq
  obtain ⟨r', hr', her'⟩ := hM'.exists_sphericalDim_eq
  have hrr : r = r' := by
    have h := congrArg Complex.re (M.sphericalDim_eq_two_mul_sum hf hfc hall hM)
    have h' := congrArg Complex.re (M'.sphericalDim_eq_two_mul_sum hf hfc hall hM')
    rw [her, Complex.ofReal_re] at h
    rw [her', Complex.ofReal_re] at h'
    rw [h, h']
    simp only [Complex.mul_re, Complex.re_sum, Complex.re_ofNat, Complex.im_ofNat, zero_mul,
      sub_zero]
    congr 1
    refine Finset.sum_congr rfl fun b _ => ?_
    have himb : ∀ (P : MinimalModularExtension B), (letI := P.ribbon;
        HasPositiveDimensions P.carrier) → (letI := P.ribbon;
          (qdim ℂ (P.incl.obj b.rep)).im = 0) := fun P hP => by
      let := P.ribbon
      have := P.simple_obj_incl b.rep
      obtain ⟨q, -, hq''⟩ := hP.exists_qdim_eq (P.incl.obj b.rep)
      simp [hq'']
    simp only [sq, Complex.mul_re, himb M hM, himb M' hM', hb b]
  subst hrr
  have hcc : c = c' := by
    rw [her, her'] at h2
    have : (c : ℂ) = (c' : ℂ) := mul_right_cancel₀ (by simp [hr.ne']) h2
    exact_mod_cast this
  subst hcc
  rw [multiplicativeCentralCharge, multiplicativeCentralCharge,
    show gaussSum ℂ M'.carrier = θ * gaussSum ℂ M.carrier from
      mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hcpos.ne') (h1.trans (by ring)), her, her']
  ring

end MinimalModularExtension

end Canon
