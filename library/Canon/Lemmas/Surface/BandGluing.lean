/-
Open discs glued along free open sides.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Gluing open discs along open sides

A cap is a set that is homeomorphic to the closed half plane with a free side on the line, a band
one that is homeomorphic to a closed strip with its two sides.  A cap and a band with a common
side make a cap, two caps with a common side a plane.  The strip with a strictly monotone
continuous map on each line is the standard band, so a closed square minus the points outside two
open pieces of opposite sides is a band too.

## Main results

* `Surface.IsCap.glue_band`, `Surface.IsCap.glue_cap`: gluing.
* `Surface.exists_homeomorph_lines`: monotone maps of the lines.
* `Surface.exists_homeomorph_of_compact`: pieces of the image of a compact set.
* `Surface.isBand_image`, `Surface.isCap_image`: pieces of a square as bands and caps.
-/

open Set Topology

namespace Surface

variable {X : Type*} [TopologicalSpace X]

/-- `A` with the side `I` is homeomorphic to a half plane, the side going to the line. -/
def IsCap (A I : Set X) : Prop :=
  ∃ h : ↥(A ∪ I) ≃ₜ ↥(univ ×ˢ Iic 0 : Set (ℝ × ℝ)), ∀ x, (h x).1.2 = 0 ↔ (x : X) ∈ I

/-- `B` with the sides `I` and `J` is homeomorphic to a strip, the sides going to its two lines. -/
def IsBand (B I J : Set X) : Prop :=
  ∃ h : ↥(B ∪ I ∪ J) ≃ₜ ↥(univ ×ˢ Icc 0 1 : Set (ℝ × ℝ)),
    (∀ x, (h x).1.2 = 0 ↔ (x : X) ∈ I) ∧ ∀ x, (h x).1.2 = 1 ↔ (x : X) ∈ J

/-- A set mapped onto a set of pairs by a homeomorphism of the pairs. -/
def imageHomeomorph {s t : Set (ℝ × ℝ)} (e : ℝ × ℝ ≃ₜ ℝ × ℝ) (h : e '' s = t) : s ≃ₜ t :=
  (e.image s).trans (Homeomorph.setCongr h)

@[simp] theorem imageHomeomorph_apply {s t : Set (ℝ × ℝ)} (e : ℝ × ℝ ≃ₜ ℝ × ℝ) (h : e '' s = t)
    (x : s) : (imageHomeomorph e h x : ℝ × ℝ) = e x :=
  rfl

/-- A band read from its other side. -/
theorem IsBand.symm {B I J : Set X} (h : IsBand B I J) : IsBand B J I := by
  obtain ⟨f, h0, h1⟩ := h
  let e : ℝ × ℝ ≃ₜ ℝ × ℝ :=
    (Homeomorph.refl ℝ).prodCongr (Homeomorph.subLeft (1 : ℝ))
  have he : e '' (univ ×ˢ Icc 0 1) = univ ×ˢ Icc 0 1 := by
    ext ⟨u, s⟩
    constructor
    · rintro ⟨⟨u', s'⟩, ⟨-, hs⟩, e'⟩
      obtain ⟨rfl, rfl⟩ : u' = u ∧ 1 - s' = s := Prod.mk.injEq _ _ _ _ ▸ e'
      exact ⟨trivial, by linarith [hs.2], by linarith [hs.1]⟩
    · rintro ⟨-, hs⟩
      exact ⟨(u, 1 - s), ⟨trivial, by linarith [hs.2], by linarith [hs.1]⟩,
        Prod.ext rfl (sub_sub_cancel _ _)⟩
  refine ⟨((Homeomorph.setCongr (union_right_comm B J I)).trans f).trans (imageHomeomorph e he),
    fun x => ?_, fun x => ?_⟩
  · show 1 - (f _).1.2 = 0 ↔ _
    rw [sub_eq_zero, eq_comm]
    exact h1 _
  · show 1 - (f _).1.2 = 1 ↔ _
    rw [sub_eq_self]
    exact h0 _

/-- **Gluing two homeomorphisms to pieces of the plane along a common line.**  The first piece goes
below the line and the second above it. -/
theorem exists_homeomorph_glue {A B I : Set X} {s : Set ℝ} (hs : s ⊆ Ici 0) (hs' : IsClosed s)
    (h0 : (0 : ℝ) ∈ s) (hI : A ∩ B = I) (hA : closure A ∩ B ⊆ A) (hB : closure B ∩ A ⊆ B)
    (f : A ≃ₜ ↥(univ ×ˢ Iic 0 : Set (ℝ × ℝ))) (hf : ∀ x, (f x).1.2 = 0 ↔ (x : X) ∈ I)
    (g : B ≃ₜ ↥(univ ×ˢ s : Set (ℝ × ℝ))) (hg : ∀ x, (g x).1.2 = 0 ↔ (x : X) ∈ I) :
    ∃ h : ↥(A ∪ B) ≃ₜ ↥(univ ×ˢ (Iic 0 ∪ s) : Set (ℝ × ℝ)),
      (∀ (x : ↥(A ∪ B)) (hx : (x : X) ∈ B), (h x).1.2 = (g ⟨x, hx⟩).1.2) ∧
        ∀ x : ↥(A ∪ B), (x : X) ∈ A → (h x).1.2 ≤ 0 := by
  classical
  have hIA : I ⊆ A := hI ▸ inter_subset_left
  have hIB : I ⊆ B := hI ▸ inter_subset_right
  -- the change of coordinate along the common line
  let fI : ↥I → ℝ := fun x => (f ⟨x, hIA x.2⟩).1.1
  let gI : ↥I → ℝ := fun x => (g ⟨x, hIB x.2⟩).1.1
  have hbot : ∀ u : ℝ, (f.symm ⟨(u, 0), trivial, self_mem_Iic⟩ : X) ∈ I := fun u =>
    (hf _).1 (by rw [f.apply_symm_apply])
  have gbot : ∀ u : ℝ, (g.symm ⟨(u, 0), trivial, h0⟩ : X) ∈ I := fun u =>
    (hg _).1 (by rw [g.apply_symm_apply])
  let φ : ℝ ≃ₜ ℝ :=
    { toFun := fun u => fI ⟨_, gbot u⟩
      invFun := fun u => gI ⟨_, hbot u⟩
      left_inv := fun u => by
        have e : f.symm ⟨((f ⟨_, hIA (gbot u)⟩).1.1, 0), trivial, self_mem_Iic⟩ = ⟨_, hIA (gbot u)⟩ := by
          rw [f.symm_apply_eq]
          exact Subtype.ext (Prod.ext rfl ((hf _).2 (gbot u)).symm)
        show (g ⟨(f.symm ⟨((f ⟨_, hIA (gbot u)⟩).1.1, 0), trivial, self_mem_Iic⟩ : X), _⟩).1.1 = u
        simp only [e, Subtype.coe_eta, g.apply_symm_apply]
      right_inv := fun u => by
        have e : g.symm ⟨((g ⟨_, hIB (hbot u)⟩).1.1, 0), trivial, h0⟩ = ⟨_, hIB (hbot u)⟩ := by
          rw [g.symm_apply_eq]
          exact Subtype.ext (Prod.ext rfl ((hg _).2 (hbot u)).symm)
        show (f ⟨(g.symm ⟨((g ⟨_, hIB (hbot u)⟩).1.1, 0), trivial, h0⟩ : X), _⟩).1.1 = u
        simp only [e, Subtype.coe_eta, f.apply_symm_apply]
      continuous_toFun := by
        show Continuous fun u : ℝ => (f ⟨_, hIA (gbot u)⟩).1.1
        fun_prop
      continuous_invFun := by
        show Continuous fun u : ℝ => (g ⟨_, hIB (hbot u)⟩).1.1
        fun_prop }
  let e : ℝ × ℝ ≃ₜ ℝ × ℝ := φ.prodCongr (Homeomorph.refl ℝ)
  have he : e '' (univ ×ˢ s) = univ ×ˢ s := by
    ext ⟨u, r⟩
    exact ⟨fun ⟨⟨u', r'⟩, ⟨_, hr⟩, e'⟩ => ⟨trivial, (Prod.ext_iff.1 e').2 ▸ hr⟩,
      fun ⟨_, hr⟩ => ⟨(φ.symm u, r), ⟨trivial, hr⟩, Prod.ext (φ.apply_symm_apply u) rfl⟩⟩
  let g' := g.trans (imageHomeomorph e he)
  have hg' : ∀ x, (g' x : ℝ × ℝ) = (φ (g x).1.1, (g x).1.2) := fun x => rfl
  have hagree : ∀ x (hxA : x ∈ A) (hxB : x ∈ B), (f ⟨x, hxA⟩).1 = (g' ⟨x, hxB⟩).1 := by
    intro x hxA hxB
    have hxI : x ∈ I := hI ▸ ⟨hxA, hxB⟩
    have e1 := (hf ⟨x, hxA⟩).2 hxI
    have e2 := (hg ⟨x, hxB⟩).2 hxI
    rw [hg']
    refine Prod.ext ?_ (e1.trans e2.symm)
    have e3 : g.symm ⟨((g ⟨x, hxB⟩).1.1, 0), trivial, h0⟩ = ⟨x, hxB⟩ := by
      rw [g.symm_apply_eq]
      exact Subtype.ext (Prod.ext rfl e2.symm)
    show _ = (f ⟨(g.symm ⟨((g ⟨x, hxB⟩).1.1, 0), trivial, h0⟩ : X), _⟩).1.1
    simp only [e3]
  let F : ↥(A ∪ B) → ↥(univ ×ˢ (Iic 0 ∪ s) : Set (ℝ × ℝ)) := fun x =>
    if hx : (x : X) ∈ A then ⟨(f ⟨x, hx⟩).1, trivial, Or.inl (f ⟨x, hx⟩).2.2⟩
    else ⟨(g' ⟨x, x.2.resolve_left hx⟩).1, trivial, Or.inr (g' ⟨x, x.2.resolve_left hx⟩).2.2⟩
  have hFA : ∀ x (hx : x ∈ A), (F ⟨x, Or.inl hx⟩).1 = (f ⟨x, hx⟩).1 := fun x hx => by
    simp only [F, dif_pos hx]
  have hFB : ∀ x (hx : x ∈ B), (F ⟨x, Or.inr hx⟩).1 = (g' ⟨x, hx⟩).1 := fun x hx => by
    by_cases hxA : x ∈ A
    · simp only [F, dif_pos hxA]
      exact hagree x hxA hx
    · simp only [F, dif_neg hxA]
  let G : ↥(univ ×ˢ (Iic 0 ∪ s) : Set (ℝ × ℝ)) → ↥(A ∪ B) := fun p =>
    if hp : p.1.2 ≤ 0 then ⟨f.symm ⟨p.1, trivial, hp⟩, Or.inl (f.symm ⟨p.1, trivial, hp⟩).2⟩
    else ⟨g'.symm ⟨p.1, trivial, p.2.2.resolve_left hp⟩,
      Or.inr (g'.symm ⟨p.1, trivial, p.2.2.resolve_left hp⟩).2⟩
  have hGs : ∀ p (hp : p.1.2 ∈ s), (G p : X) = g'.symm ⟨p.1, trivial, hp⟩ := by
    intro p hp
    by_cases hp0 : p.1.2 ≤ 0
    · simp only [G, dif_pos hp0]
      set z := f.symm ⟨p.1, trivial, hp0⟩ with hz
      have hzI : (z : X) ∈ I := (hf z).1 (by rw [hz, f.apply_symm_apply]; exact le_antisymm hp0 (hs hp))
      have e1 := hagree z.1 z.2 (hIB hzI)
      have e0 : (f z).1 = p.1 := by rw [hz, f.apply_symm_apply]
      have e2 : g'.symm ⟨p.1, trivial, hp⟩ = ⟨z, hIB hzI⟩ := by
        rw [g'.symm_apply_eq]
        exact Subtype.ext (e0.symm.trans e1)
      rw [e2]
    · simp only [G, dif_neg hp0]
  refine ⟨⟨⟨F, G, fun x => ?_, fun p => ?_⟩, ?_, ?_⟩, fun x hx => ?_, fun x hx => ?_⟩
  · rcases x with ⟨x, hxA | hxB⟩
    · have h2 : (F ⟨x, Or.inl hxA⟩).1.2 ≤ 0 := by rw [hFA x hxA]; exact (f ⟨x, hxA⟩).2.2
      refine Subtype.ext ?_
      show (G (F _) : X) = x
      simp only [G, dif_pos h2]
      simp only [hFA x hxA, Subtype.coe_eta, f.symm_apply_apply]
    · have h2 : (F ⟨x, Or.inr hxB⟩).1.2 ∈ s := by rw [hFB x hxB]; exact (g' ⟨x, hxB⟩).2.2
      refine Subtype.ext ?_
      rw [hGs _ h2]
      simp only [hFB x hxB, Subtype.coe_eta, g'.symm_apply_apply]
  · refine Subtype.ext ?_
    by_cases hp : p.1.2 ≤ 0
    · simp only [G, dif_pos hp]
      rw [hFA _ (f.symm _).2, Subtype.coe_eta, f.apply_symm_apply]
    · simp only [G, dif_neg hp]
      rw [hFB _ (g'.symm _).2, Subtype.coe_eta, g'.apply_symm_apply]
  · have hcov : {x : ↥(A ∪ B) | (x : X) ∈ A} ∪ {x : ↥(A ∪ B) | (x : X) ∈ B} = univ :=
      eq_univ_of_forall fun x => x.2
    have hAc : IsClosed {x : ↥(A ∪ B) | (x : X) ∈ A} := by
      convert (isClosed_closure (s := A)).preimage (continuous_subtype_val (p := (· ∈ A ∪ B)))
      ext x
      exact ⟨fun hx => subset_closure hx, fun hx => x.2.elim id fun hB' => hA ⟨hx, hB'⟩⟩
    have hBc : IsClosed {x : ↥(A ∪ B) | (x : X) ∈ B} := by
      convert (isClosed_closure (s := B)).preimage (continuous_subtype_val (p := (· ∈ A ∪ B)))
      ext x
      exact ⟨fun hx => subset_closure hx, fun hx => x.2.elim (fun hA' => hB ⟨hx, hA'⟩) id⟩
    rw [← continuousOn_univ, ← hcov]
    refine ContinuousOn.union_of_isClosed ?_ ?_ hAc hBc <;>
      rw [continuousOn_iff_continuous_domRestrict] <;> refine Continuous.subtype_mk ?_ _
    · refine Continuous.congr (f := fun x : {x : ↥(A ∪ B) | (x : X) ∈ A} => (f ⟨x.1.1, x.2⟩).1)
        (by fun_prop) fun x => (hFA x.1.1 x.2).symm
    · refine Continuous.congr (f := fun x : {x : ↥(A ∪ B) | (x : X) ∈ B} => (g' ⟨x.1.1, x.2⟩).1)
        (by fun_prop) fun x => (hFB x.1.1 x.2).symm
  · have hcov : {p : ↥(univ ×ˢ (Iic 0 ∪ s) : Set (ℝ × ℝ)) | p.1.2 ≤ 0} ∪ {p | p.1.2 ∈ s} = univ :=
      eq_univ_of_forall fun p => p.2.2
    rw [← continuousOn_univ, ← hcov]
    refine ContinuousOn.union_of_isClosed ?_ ?_ (isClosed_le (by fun_prop) continuous_const)
      (hs'.preimage (by fun_prop)) <;>
      rw [continuousOn_iff_continuous_domRestrict] <;> refine Continuous.subtype_mk ?_ _
    · refine Continuous.congr (f := fun p : {p : ↥(univ ×ˢ (Iic 0 ∪ s) : Set (ℝ × ℝ)) |
          p.1.2 ≤ 0} => (f.symm ⟨p.1.1, trivial, p.2⟩ : X)) (by fun_prop) fun p => ?_
      exact (congrArg Subtype.val (show G p.1 = ⟨_, Or.inl (f.symm ⟨p.1.1, trivial, p.2⟩).2⟩ from
        dif_pos (show p.1.1.2 ≤ 0 from p.2))).symm
    · refine Continuous.congr (f := fun p : {p : ↥(univ ×ˢ (Iic 0 ∪ s) : Set (ℝ × ℝ)) |
          p.1.2 ∈ s} => (g'.symm ⟨p.1.1, trivial, p.2⟩ : X)) (by fun_prop) fun p => (hGs p.1 p.2).symm
  · show (F x).1.2 = _
    exact (congrArg Prod.snd (hFB x.1 hx) :)
  · show (F x).1.2 ≤ 0
    exact (congrArg Prod.snd (hFA x.1 hx)).trans_le (f ⟨x, hx⟩).2.2

/-- **A cap and a band with a common side make a cap.** -/
theorem IsCap.glue_band {A B I J : Set X} (hA : IsCap A I) (hB : IsBand B I J)
    (hd : (A ∪ I) ∩ (B ∪ I ∪ J) = I) (hcl : closure (A ∪ I) ∩ (B ∪ I ∪ J) ⊆ A ∪ I)
    (hcl' : closure (B ∪ I ∪ J) ∩ (A ∪ I) ⊆ B ∪ I ∪ J) : IsCap (A ∪ I ∪ B) J := by
  obtain ⟨f, hf⟩ := hA
  obtain ⟨g, hg0, hg1⟩ := hB
  obtain ⟨h, hh⟩ := exists_homeomorph_glue (s := Icc 0 1) (fun x hx => hx.1) isClosed_Icc
    ⟨le_rfl, zero_le_one⟩ hd hcl hcl' f hf g hg0
  let e : ℝ × ℝ ≃ₜ ℝ × ℝ := (Homeomorph.refl ℝ).prodCongr (Homeomorph.subRight (1 : ℝ))
  have he : e '' (univ ×ˢ (Iic 0 ∪ Icc 0 1)) = univ ×ˢ Iic 0 := by
    rw [Iic_union_Icc_eq_Iic zero_le_one]
    ext ⟨u, r⟩
    constructor
    · rintro ⟨⟨u', r'⟩, ⟨-, hr⟩, e'⟩
      obtain ⟨rfl, rfl⟩ : u' = u ∧ r' - 1 = r := Prod.mk.injEq _ _ _ _ ▸ e'
      exact ⟨trivial, by have : r' ≤ 1 := hr; show r' - 1 ≤ 0; linarith⟩
    · rintro ⟨-, hr⟩
      exact ⟨(u, r + 1), ⟨trivial, by have : r ≤ 0 := hr; show r + 1 ≤ 1; linarith⟩,
        Prod.ext rfl (add_sub_cancel_right _ _)⟩
  have hset : A ∪ I ∪ B ∪ J = A ∪ I ∪ (B ∪ I ∪ J) := by
    ext x; simp only [mem_union]; tauto
  refine ⟨((Homeomorph.setCongr hset).trans h).trans (imageHomeomorph e he), fun x => ?_⟩
  show (h (Homeomorph.setCongr hset x)).1.2 - 1 = 0 ↔ _
  rw [sub_eq_zero]
  by_cases hx : (x : X) ∈ B ∪ I ∪ J
  · rw [hh.1 (Homeomorph.setCongr hset x) hx]
    exact hg1 _
  · refine iff_of_false (fun e1 => ?_) fun hxJ => hx (Or.inr hxJ)
    have hxA : (x : X) ∈ A ∪ I := (Homeomorph.setCongr hset x).2.resolve_right hx
    have := hh.2 (Homeomorph.setCongr hset x) hxA
    linarith

/-- **Two caps with a common side make a plane.** -/
theorem IsCap.glue_cap {A B I : Set X} (hA : IsCap A I) (hB : IsCap B I)
    (hd : (A ∪ I) ∩ (B ∪ I) = I) (hcl : closure (A ∪ I) ∩ (B ∪ I) ⊆ A ∪ I)
    (hcl' : closure (B ∪ I) ∩ (A ∪ I) ⊆ B ∪ I) :
    Nonempty (↥(A ∪ I ∪ B) ≃ₜ Metric.ball (0 : ℂ) 1) := by
  obtain ⟨f, hf⟩ := hA
  obtain ⟨g, hg⟩ := hB
  let e : ℝ × ℝ ≃ₜ ℝ × ℝ := (Homeomorph.refl ℝ).prodCongr (Homeomorph.neg ℝ)
  have he : e '' (univ ×ˢ Iic 0) = univ ×ˢ Ici 0 := by
    ext ⟨u, r⟩
    constructor
    · rintro ⟨⟨u', r'⟩, ⟨-, hr⟩, e'⟩
      obtain ⟨rfl, rfl⟩ : u' = u ∧ -r' = r := Prod.mk.injEq _ _ _ _ ▸ e'
      exact ⟨trivial, show (0 : ℝ) ≤ -r' from neg_nonneg.2 hr⟩
    · rintro ⟨-, hr⟩
      exact ⟨(u, -r), ⟨trivial, show -r ≤ (0 : ℝ) from neg_nonpos.2 hr⟩, Prod.ext rfl (neg_neg r)⟩
  obtain ⟨h, -⟩ := exists_homeomorph_glue (s := Ici 0) Subset.rfl isClosed_Ici self_mem_Ici hd hcl
    hcl' f hf (g.trans (imageHomeomorph e he)) fun x => by
      show -(g x).1.2 = 0 ↔ _
      rw [neg_eq_zero]
      exact hg x
  have hset : A ∪ I ∪ B = A ∪ I ∪ (B ∪ I) := by
    ext x; simp only [mem_union]; tauto
  have hu : (univ ×ˢ (Iic 0 ∪ Ici 0) : Set (ℝ × ℝ)) = univ := by simp [Iic_union_Ici]
  exact ⟨((((Homeomorph.setCongr hset).trans h).trans (Homeomorph.setCongr hu)).trans
    (Homeomorph.Set.univ (ℝ × ℝ))).trans
    (Complex.equivRealProdCLM.symm.toHomeomorph.trans Homeomorph.unitBall)⟩

/-! ### Models -/

/-- **Monotone maps of lines.**  A continuous family of strictly monotone maps of the line maps
the product of the line and the parameters onto the union of their ranges. -/
theorem exists_homeomorph_lines {T : Set ℝ} {g : ℝ → ℝ → ℝ}
    (hg : ContinuousOn (fun p : ℝ × ℝ => g p.2 p.1) (univ ×ˢ T))
    (hmono : ∀ r ∈ T, StrictMono (g r)) :
    ∃ h : ↥(univ ×ˢ T : Set (ℝ × ℝ)) ≃ₜ ↥{q : ℝ × ℝ | q.2 ∈ T ∧ q.1 ∈ range (g q.2)},
      ∀ p, (h p).1 = (g p.1.2 p.1.1, p.1.2) := by
  let F : ↥(univ ×ˢ T : Set (ℝ × ℝ)) → ↥{q : ℝ × ℝ | q.2 ∈ T ∧ q.1 ∈ range (g q.2)} :=
    fun p => ⟨(g p.1.2 p.1.1, p.1.2), p.2.2, p.1.1, rfl⟩
  have hF : Function.Bijective F := by
    refine ⟨fun p q e => ?_, fun q => ?_⟩
    · obtain ⟨e1, e2⟩ := Prod.mk.injEq _ _ _ _ ▸ congrArg Subtype.val e
      rw [e2] at e1
      exact Subtype.ext (Prod.ext ((hmono _ q.2.2).injective e1) e2)
    · obtain ⟨t, ht⟩ := q.2.2
      exact ⟨⟨(t, q.1.2), trivial, q.2.1⟩, Subtype.ext (Prod.ext ht rfl)⟩
  have hFc : Continuous F := by
    refine Continuous.subtype_mk ?_ _
    exact ((continuousOn_iff_continuous_domRestrict.1 hg).prodMk
      (continuous_snd.comp continuous_subtype_val) :)
  refine ⟨⟨Equiv.ofBijective F hF, hFc, ?_⟩, fun p => rfl⟩
  refine continuous_iff_continuousAt.2 fun q => ?_
  set p := (Equiv.ofBijective F hF).symm q with hp
  have hq : F p = q := (Equiv.ofBijective F hF).apply_symm_apply q
  rw [ContinuousAt, tendsto_subtype_rng, nhds_prod_eq]
  refine Filter.Tendsto.prodMk ?_ ?_
  · show Filter.Tendsto _ _ (𝓝 p.1.1)
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hlo : g q.1.2 (p.1.1 - ε / 2) < q.1.1 ∧ q.1.1 < g q.1.2 (p.1.1 + ε / 2) := by
      rw [← hq]
      exact ⟨hmono _ p.2.2 (by linarith), hmono _ p.2.2 (by linarith)⟩
    have key : ∀ t : ℝ, ContinuousAt
        (fun r : ↥{q : ℝ × ℝ | q.2 ∈ T ∧ q.1 ∈ range (g q.2)} => g r.1.2 t) q := fun t =>
      ((continuousOn_iff_continuous_domRestrict.1 hg).comp
        (f := fun r : ↥{q : ℝ × ℝ | q.2 ∈ T ∧ q.1 ∈ range (g q.2)} =>
          (⟨(t, r.1.2), trivial, r.2.1⟩ : ↥(univ ×ˢ T : Set (ℝ × ℝ))))
        (Continuous.subtype_mk (by fun_prop) _)).continuousAt
    have hfst : ContinuousAt
        (fun r : ↥{q : ℝ × ℝ | q.2 ∈ T ∧ q.1 ∈ range (g q.2)} => r.1.1) q := by fun_prop
    filter_upwards [(key _).eventually_lt hfst hlo.1, hfst.eventually_lt (key _) hlo.2] with r h1 h2
    set z := (Equiv.ofBijective F hF).symm r with hz
    have hr : F z = r := (Equiv.ofBijective F hF).apply_symm_apply r
    rw [← hr] at h1 h2
    have h3 := (hmono _ z.2.2).lt_iff_lt.1 h1
    have h4 := (hmono _ z.2.2).lt_iff_lt.1 h2
    show dist z.1.1 p.1.1 < ε
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  · have e : (fun r : ↥{q : ℝ × ℝ | q.2 ∈ T ∧ q.1 ∈ range (g q.2)} =>
        ((Equiv.ofBijective F hF).symm r).1.2) = fun r => r.1.2 := by
      funext r
      exact congrArg (fun z => z.1.2) ((Equiv.ofBijective F hF).apply_symm_apply r)
    have e' : p.1.2 = q.1.2 := congrArg (fun z => z.1.2) hq
    show Filter.Tendsto (fun r : ↥{q : ℝ × ℝ | q.2 ∈ T ∧ q.1 ∈ range (g q.2)} =>
        ((Equiv.ofBijective F hF).symm r).1.2) _ (𝓝 p.1.2)
    rw [e, e']
    exact (continuous_snd.comp continuous_subtype_val).continuousAt

/-- **Pieces of the image of a compact set.**  A continuous map of a compact set is a
homeomorphism on a piece whose points share their values with no others. -/
theorem exists_homeomorph_of_compact [T2Space X] {Z : Type*} [TopologicalSpace Z] {K W : Set Z}
    {Q : Z → X} (hK : IsCompact K) (hQ : ContinuousOn Q K) (hWK : W ⊆ K)
    (hfib : ∀ x ∈ W, ∀ y ∈ K, Q x = Q y → y = x) :
    ∃ h : W ≃ₜ ↥(Q '' W), ∀ x, (h x : X) = Q x := by
  let F : W → ↥(Q '' W) := fun x => ⟨Q x, mem_image_of_mem Q x.2⟩
  have hF : Function.Bijective F :=
    ⟨fun x y e => Subtype.ext (hfib x x.2 y (hWK y.2) (congrArg Subtype.val e)).symm,
      fun ⟨_, x, hx, e⟩ => ⟨⟨x, hx⟩, Subtype.ext e⟩⟩
  have hFc : Continuous F :=
    ((continuousOn_iff_continuous_domRestrict.1 (hQ.mono hWK))).subtype_mk _
  have hclosed : IsClosedMap F := by
    intro C hC
    obtain ⟨C', hC', rfl⟩ := isClosed_induced_iff.1 hC
    have e : F '' (Subtype.val ⁻¹' C') = Subtype.val ⁻¹' (Q '' (K ∩ C')) := by
      ext ⟨_, w, hw, rfl⟩
      constructor
      · rintro ⟨x, hx, e⟩
        exact ⟨x, ⟨hWK x.2, hx⟩, congrArg Subtype.val e⟩
      · rintro ⟨y, ⟨hy, hyC⟩, e⟩
        obtain rfl := hfib w hw y hy e.symm
        exact ⟨⟨y, hw⟩, hyC, rfl⟩
    rw [e]
    exact ((hK.inter_right hC').image_of_continuousOn (hQ.mono inter_subset_left)).isClosed.preimage
      continuous_subtype_val
  exact ⟨Equiv.toHomeomorphOfContinuousClosed (Equiv.ofBijective F hF) hFc hclosed, fun x => rfl⟩

/-! ### Pieces of a square -/

/-- The line pressed onto an interval about the origin. -/
noncomputable def press (t : ℝ) : ℝ :=
  t / (1 + |t|)

/-- The inverse of `Surface.press`. -/
noncomputable def unpress (x : ℝ) : ℝ :=
  x / (1 - |x|)

theorem press_mem (t : ℝ) : press t ∈ Ioo (-1 : ℝ) 1 := by
  have h : (0 : ℝ) < 1 + |t| := by positivity
  rw [press, mem_Ioo, lt_div_iff₀ h, div_lt_iff₀ h]
  exact ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩

theorem continuous_press : Continuous press := by
  unfold press
  exact continuous_id.div (by fun_prop) fun t => by positivity

theorem abs_lt_one_of_mem {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) : |x| < 1 :=
  abs_lt.2 ⟨hx.1, hx.2⟩

theorem continuousOn_unpress : ContinuousOn unpress (Ioo (-1) 1) := by
  unfold unpress
  exact continuousOn_id.div (by fun_prop) fun x hx => by
    have := abs_lt_one_of_mem hx
    linarith

theorem unpress_press (t : ℝ) : unpress (press t) = t := by
  have h : (0 : ℝ) < 1 + |t| := by positivity
  rw [unpress, press, abs_div, abs_of_pos h]
  field_simp
  ring

theorem press_unpress {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) : press (unpress x) = x := by
  have h : (0 : ℝ) < 1 - |x| := by linarith [abs_lt_one_of_mem hx]
  rw [unpress, press, abs_div, abs_of_pos h]
  field_simp
  ring

theorem strictMono_press : StrictMono press := by
  have h : StrictMono press ∨ StrictAnti press :=
    continuous_press.strictMono_of_inj
      (Function.LeftInverse.injective (g := unpress) unpress_press)
  rcases h with h | h
  · exact h
  · exact absurd (h zero_lt_one) (by simp [press])

theorem strictMonoOn_unpress : StrictMonoOn unpress (Ioo (-1) 1) := fun x hx y hy hxy => by
  by_contra hle
  have := strictMono_press.monotone (not_lt.1 hle)
  rw [press_unpress hx, press_unpress hy] at this
  linarith

/-- The points of a square above the parameters `T` of the lines, those on the lowest and the
highest line within the intervals `(a, b)` and `(a', b')`. -/
def squarePiece (T : Set ℝ) (a b a' b' : ℝ) : Set (ℝ × ℝ) :=
  {z | (z.2 + 1) / 2 ∈ T ∧ z.1 ∈ Ioo (-1 : ℝ) 1 ∧ (z.2 = -1 → z.1 ∈ Ioo a b) ∧
    (z.2 = 1 → z.1 ∈ Ioo a' b')}

/-- A piece of the square is a product of the line and the parameters. -/
theorem exists_homeomorph_squarePiece {T : Set ℝ} (hT : T ⊆ Icc 0 1) {a b a' b' : ℝ} (ha : -1 ≤ a)
    (hab : a < b) (hb : b ≤ 1) (ha' : -1 ≤ a') (hab' : a' < b') (hb' : b' ≤ 1) :
    ∃ h : ↥(univ ×ˢ T : Set (ℝ × ℝ)) ≃ₜ ↥(squarePiece T a b a' b'),
      ∀ p, (h p).1.2 = 2 * p.1.2 - 1 := by
  let sub : ℝ → ℝ → ℝ → ℝ := fun a b t => unpress (a + (b - a) * ((press t + 1) / 2))
  have hmem : ∀ {a b : ℝ}, -1 ≤ a → a < b → b ≤ 1 → ∀ t : ℝ,
      a + (b - a) * ((press t + 1) / 2) ∈ Ioo a b ∧
        a + (b - a) * ((press t + 1) / 2) ∈ Ioo (-1 : ℝ) 1 := fun ha hab hb t => by
    obtain ⟨h1, h2⟩ := press_mem t
    have e1 : 0 < (press t + 1) / 2 := by linarith
    have e2 : (press t + 1) / 2 < 1 := by linarith
    constructor <;> constructor <;> nlinarith
  have hsub : ∀ {a b : ℝ}, -1 ≤ a → a < b → b ≤ 1 → StrictMono (sub a b) ∧ Continuous (sub a b) ∧
      ∀ u, u ∈ range (sub a b) ↔ press u ∈ Ioo a b := fun {a b} ha hab hb => by
    refine ⟨fun t t' htt => strictMonoOn_unpress (hmem ha hab hb t).2 (hmem ha hab hb t').2 ?_,
      continuousOn_unpress.comp_continuous
        (by have := continuous_press; fun_prop) (fun t => (hmem ha hab hb t).2),
      fun u => ⟨?_, fun hu => ?_⟩⟩
    · have := strictMono_press htt
      nlinarith
    · rintro ⟨t, rfl⟩
      rw [press_unpress (hmem ha hab hb t).2]
      exact (hmem ha hab hb t).1
    · have hx : 2 * ((press u - a) / (b - a)) - 1 ∈ Ioo (-1 : ℝ) 1 := by
        have hpos : 0 < b - a := by linarith
        have e1 : 0 < (press u - a) / (b - a) := div_pos (by linarith [hu.1]) hpos
        have e2 : (press u - a) / (b - a) < 1 := (div_lt_one hpos).2 (by linarith [hu.2])
        constructor <;> linarith
      refine ⟨unpress (2 * ((press u - a) / (b - a)) - 1), ?_⟩
      have hne : b - a ≠ 0 := by linarith
      show unpress (a + (b - a) * ((press (unpress _) + 1) / 2)) = u
      rw [press_unpress hx, show a + (b - a) * ((2 * ((press u - a) / (b - a)) - 1 + 1) / 2) =
        press u by field_simp; ring, unpress_press]
  obtain ⟨hm0, hc0, hr0⟩ := hsub ha hab hb
  obtain ⟨hm1, hc1, hr1⟩ := hsub ha' hab' hb'
  let g : ℝ → ℝ → ℝ := fun r t => (1 - r) * sub a b t + r * sub a' b' t + r * (1 - r) * t
  have hgc : Continuous fun p : ℝ × ℝ => g p.2 p.1 :=
    (((continuous_const.sub continuous_snd).mul (hc0.comp continuous_fst)).add
      (continuous_snd.mul (hc1.comp continuous_fst))).add
      ((continuous_snd.mul (continuous_const.sub continuous_snd)).mul continuous_fst)
  have hgm : ∀ r ∈ T, StrictMono (g r) := fun r hr t t' htt => by
    obtain ⟨r0, r1⟩ := hT hr
    have e0 := hm0 htt
    have e1 := hm1 htt
    rcases r0.eq_or_lt with rfl | r0'
    · simp only [g]
      nlinarith
    · simp only [g]
      nlinarith [mul_nonneg (sub_nonneg.2 r1) (sub_nonneg.2 e0.le),
        mul_pos r0' (sub_pos.2 e1),
        mul_nonneg (mul_nonneg r0 (sub_nonneg.2 r1)) (sub_nonneg.2 htt.le)]
  have hsurj : ∀ r ∈ Ioo (0 : ℝ) 1, Function.Surjective (g r) := fun r hr => by
    have hgr : Continuous (g r) := hgc.comp (continuous_id.prodMk continuous_const)
    have hk : 0 < r * (1 - r) := mul_pos hr.1 (by linarith [hr.2])
    refine hgr.surjective ?_ ?_
    · refine Filter.tendsto_atTop_mono' _ ?_ (Filter.tendsto_atTop_add_const_left _
        ((1 - r) * sub a b 0 + r * sub a' b' 0) (Filter.Tendsto.const_mul_atTop hk Filter.tendsto_id))
      filter_upwards [Filter.eventually_ge_atTop 0] with t ht
      have e0 := mul_le_mul_of_nonneg_left (hm0.monotone ht) (show (0 : ℝ) ≤ 1 - r by linarith [hr.2])
      have e1 := mul_le_mul_of_nonneg_left (hm1.monotone ht) hr.1.le
      simp only [g, id]
      linarith
    · refine Filter.tendsto_atBot_mono' _ ?_ (Filter.tendsto_atBot_add_const_left _
        ((1 - r) * sub a b 0 + r * sub a' b' 0) (Filter.Tendsto.const_mul_atBot hk Filter.tendsto_id))
      filter_upwards [Filter.eventually_le_atBot 0] with t ht
      have e0 := mul_le_mul_of_nonneg_left (hm0.monotone ht) (show (0 : ℝ) ≤ 1 - r by linarith [hr.2])
      have e1 := mul_le_mul_of_nonneg_left (hm1.monotone ht) hr.1.le
      simp only [g, id]
      linarith
  obtain ⟨h, hh⟩ := exists_homeomorph_lines (T := T) hgc.continuousOn hgm
  have hset : ∀ q : ℝ × ℝ, (q.2 ∈ T ∧ q.1 ∈ range (g q.2)) ↔
      (press q.1, 2 * q.2 - 1) ∈ squarePiece T a b a' b' := by
    rintro ⟨u, r⟩
    simp only [squarePiece, mem_ofPred_eq, sub_add_cancel, mul_div_cancel_left₀ r (two_ne_zero' ℝ)]
    refine ⟨fun ⟨hr, hu⟩ => ⟨hr, press_mem u, fun e => ?_, fun e => ?_⟩, fun ⟨hr, _, h0, h1⟩ =>
      ⟨hr, ?_⟩⟩
    · obtain rfl : r = 0 := by linarith
      rw [← hr0]
      simpa [g] using hu
    · obtain rfl : r = 1 := by linarith
      rw [← hr1]
      simpa [g] using hu
    · rcases (hT hr).1.eq_or_lt with rfl | r0
      · simpa [g] using (hr0 u).2 (h0 (by norm_num))
      rcases (hT hr).2.eq_or_lt with rfl | r1
      · simpa [g] using (hr1 u).2 (h1 (by norm_num))
      · exact hsurj r ⟨r0, r1⟩ u
  have hfwd : ∀ z ∈ squarePiece T a b a' b',
      (press (unpress z.1), 2 * ((z.2 + 1) / 2) - 1) = z := fun z hz =>
    Prod.ext (press_unpress hz.2.1) (by ring)
  let k : ↥{q : ℝ × ℝ | q.2 ∈ T ∧ q.1 ∈ range (g q.2)} ≃ₜ ↥(squarePiece T a b a' b') :=
    { toFun := fun q => ⟨(press q.1.1, 2 * q.1.2 - 1), (hset q.1).1 q.2⟩
      invFun := fun z => ⟨(unpress z.1.1, (z.1.2 + 1) / 2),
        (hset (unpress z.1.1, (z.1.2 + 1) / 2)).2 (by rw [hfwd z.1 z.2]; exact z.2)⟩
      left_inv := fun q => Subtype.ext (Prod.ext (unpress_press _) (by simp))
      right_inv := fun z => Subtype.ext (hfwd z.1 z.2)
      continuous_toFun := Continuous.subtype_mk (Continuous.prodMk
        (continuous_press.comp (continuous_fst.comp continuous_subtype_val)) (by fun_prop)) _
      continuous_invFun := Continuous.subtype_mk (Continuous.prodMk
        (continuousOn_unpress.comp_continuous (continuous_fst.comp continuous_subtype_val)
          fun z => z.2.2.1) (by fun_prop)) _ }
  exact ⟨h.trans k, fun p => by
    show 2 * (h p).1.2 - 1 = _
    rw [hh]⟩

variable [T2Space X] {Q : ℝ × ℝ → X} {a b a' b' : ℝ}

/-- **A square minus the rest of two opposite sides is a band.** -/
theorem isBand_image (hQ : ContinuousOn Q (Icc (-1) 1 ×ˢ Icc (-1) 1)) (ha : -1 ≤ a) (hab : a < b)
    (hb : b ≤ 1) (ha' : -1 ≤ a') (hab' : a' < b') (hb' : b' ≤ 1)
    (hfib : ∀ x ∈ squarePiece (Icc 0 1) a b a' b', ∀ y ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
      Q x = Q y → y = x) :
    IsBand (Q '' Ioo (-1) 1 ×ˢ Ioo (-1) 1) (Q '' Ioo a b ×ˢ {-1}) (Q '' Ioo a' b' ×ˢ {1}) := by
  have hset : squarePiece (Icc 0 1) a b a' b' =
      Ioo (-1) 1 ×ˢ Ioo (-1) 1 ∪ Ioo a b ×ˢ {-1} ∪ Ioo a' b' ×ˢ {1} := by
    ext ⟨x, y⟩
    simp only [squarePiece, mem_ofPred_eq, mem_union, mem_prod, mem_Icc, mem_Ioo, mem_singleton_iff]
    constructor
    · rintro ⟨⟨h0, h1⟩, hx, hbot, htop⟩
      rcases (show -1 ≤ y by linarith).eq_or_lt with rfl | h0'
      · exact Or.inl (Or.inr ⟨hbot rfl, rfl⟩)
      rcases (show y ≤ 1 by linarith).eq_or_lt with rfl | h1'
      · exact Or.inr ⟨htop rfl, rfl⟩
      · exact Or.inl (Or.inl ⟨hx, h0', h1'⟩)
    · rintro ((⟨hx, hy⟩ | ⟨hx, rfl⟩) | ⟨hx, rfl⟩)
      · exact ⟨⟨by linarith, by linarith⟩, hx, fun e => by linarith, fun e => by linarith⟩
      · exact ⟨by norm_num, ⟨by linarith, by linarith⟩, fun _ => hx, fun e => by norm_num at e⟩
      · exact ⟨by norm_num, ⟨by linarith, by linarith⟩, fun e => by norm_num at e, fun _ => hx⟩
  obtain ⟨k, hk⟩ := exists_homeomorph_squarePiece (T := Icc 0 1) Subset.rfl ha hab hb ha' hab' hb'
  have hsub : squarePiece (Icc 0 1) a b a' b' ⊆ Icc (-1) 1 ×ˢ Icc (-1) 1 := fun z hz =>
    ⟨Ioo_subset_Icc_self hz.2.1, by linarith [hz.1.1], by linarith [hz.1.2]⟩
  obtain ⟨q, hq⟩ := exists_homeomorph_of_compact (isCompact_Icc.prod isCompact_Icc) hQ hsub hfib
  have himg : Q '' squarePiece (Icc 0 1) a b a' b' =
      Q '' Ioo (-1) 1 ×ˢ Ioo (-1) 1 ∪ Q '' Ioo a b ×ˢ {-1} ∪ Q '' Ioo a' b' ×ˢ {1} := by
    rw [hset, image_union, image_union]
  let f := ((k.trans q).trans (Homeomorph.setCongr himg)).symm
  have hval : ∀ x, Q (k (f x)).1 = x ∧ (k (f x)).1.2 = 2 * (f x).1.2 - 1 := fun x => by
    refine ⟨?_, hk _⟩
    rw [← hq]
    exact congrArg Subtype.val
      (((k.trans q).trans (Homeomorph.setCongr himg)).apply_symm_apply x)
  refine ⟨f, fun x => ⟨fun e => ?_, ?_⟩, fun x => ⟨fun e => ?_, ?_⟩⟩
  · obtain ⟨e1, e2⟩ := hval x
    have e3 : (k (f x)).1.2 = -1 := by rw [e2, e]; norm_num
    exact ⟨(k (f x)).1, ⟨(k (f x)).2.2.2.1 e3, e3⟩, e1⟩
  · rintro ⟨w, ⟨hw, hw'⟩, e⟩
    obtain ⟨e1, e2⟩ := hval x
    have hwp : w ∈ squarePiece (Icc 0 1) a b a' b' := hset ▸ Or.inl (Or.inr ⟨hw, hw'⟩)
    have e4 := hfib _ (k (f x)).2 w (hsub hwp) (e1.trans e.symm)
    rw [← e4, mem_singleton_iff.1 hw'] at e2
    linarith
  · obtain ⟨e1, e2⟩ := hval x
    have e3 : (k (f x)).1.2 = 1 := by rw [e2, e]; norm_num
    exact ⟨(k (f x)).1, ⟨(k (f x)).2.2.2.2 e3, e3⟩, e1⟩
  · rintro ⟨w, ⟨hw, hw'⟩, e⟩
    obtain ⟨e1, e2⟩ := hval x
    have hwp : w ∈ squarePiece (Icc 0 1) a b a' b' := hset ▸ Or.inr ⟨hw, hw'⟩
    have e4 := hfib _ (k (f x)).2 w (hsub hwp) (e1.trans e.symm)
    rw [← e4, mem_singleton_iff.1 hw'] at e2
    linarith

/-- **A square minus the rest of one side is a cap.** -/
theorem isCap_image (hQ : ContinuousOn Q (Icc (-1) 1 ×ˢ Icc (-1) 1)) (ha : -1 ≤ a) (hab : a < b)
    (hb : b ≤ 1)
    (hfib : ∀ x ∈ squarePiece (Ico 0 1) a b a b, ∀ y ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
      Q x = Q y → y = x) :
    IsCap (Q '' Ioo (-1) 1 ×ˢ Ioo (-1) 1) (Q '' Ioo a b ×ˢ {-1}) := by
  have hset : squarePiece (Ico 0 1) a b a b = Ioo (-1) 1 ×ˢ Ioo (-1) 1 ∪ Ioo a b ×ˢ {-1} := by
    ext ⟨x, y⟩
    simp only [squarePiece, mem_ofPred_eq, mem_union, mem_prod, mem_Ico, mem_Ioo, mem_singleton_iff]
    constructor
    · rintro ⟨⟨h0, h1⟩, hx, hbot, -⟩
      rcases (show -1 ≤ y by linarith).eq_or_lt with rfl | h0'
      · exact Or.inr ⟨hbot rfl, rfl⟩
      · exact Or.inl ⟨hx, h0', by linarith⟩
    · rintro (⟨hx, hy⟩ | ⟨hx, rfl⟩)
      · exact ⟨⟨by linarith, by linarith⟩, hx, fun e => by linarith, fun e => by linarith⟩
      · exact ⟨by norm_num, ⟨by linarith, by linarith⟩, fun _ => hx, fun e => by norm_num at e⟩
  obtain ⟨k, hk⟩ := exists_homeomorph_squarePiece (T := Ico 0 1) Ico_subset_Icc_self ha hab hb ha
    hab hb
  let μ : ↥(univ ×ˢ Ico 0 1 : Set (ℝ × ℝ)) ≃ₜ ↥(univ ×ˢ Iic 0 : Set (ℝ × ℝ)) :=
    { toFun := fun p => ⟨(p.1.1, -p.1.2 / (1 - p.1.2)), trivial,
        div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 p.2.2.1) (sub_nonneg.2 p.2.2.2.le)⟩
      invFun := fun p => ⟨(p.1.1, -p.1.2 / (1 - p.1.2)), trivial, by
        have : p.1.2 ≤ 0 := p.2.2
        refine ⟨div_nonneg (by linarith) (by linarith), ?_⟩
        rw [div_lt_one (by linarith)]
        linarith⟩
      left_inv := fun p => by
        have h1 : 1 - p.1.2 ≠ 0 := by linarith [p.2.2.2]
        refine Subtype.ext (Prod.ext rfl ?_)
        show -(-p.1.2 / (1 - p.1.2)) / (1 - -p.1.2 / (1 - p.1.2)) = _
        field_simp
        ring
      right_inv := fun p => by
        have h1 : 1 - p.1.2 ≠ 0 := by
          have : p.1.2 ≤ 0 := p.2.2
          linarith
        refine Subtype.ext (Prod.ext rfl ?_)
        show -(-p.1.2 / (1 - p.1.2)) / (1 - -p.1.2 / (1 - p.1.2)) = _
        field_simp
        ring
      continuous_toFun := Continuous.subtype_mk (Continuous.prodMk (by fun_prop)
        (Continuous.div (by fun_prop) (by fun_prop) fun p => by linarith [p.2.2.2])) _
      continuous_invFun := Continuous.subtype_mk (Continuous.prodMk (by fun_prop)
        (Continuous.div (by fun_prop) (by fun_prop) fun p => by
          have : p.1.2 ≤ 0 := p.2.2
          linarith)) _ }
  have hsub : squarePiece (Ico 0 1) a b a b ⊆ Icc (-1) 1 ×ˢ Icc (-1) 1 := fun z hz =>
    ⟨Ioo_subset_Icc_self hz.2.1, by linarith [hz.1.1], by linarith [hz.1.2]⟩
  obtain ⟨q, hq⟩ := exists_homeomorph_of_compact (isCompact_Icc.prod isCompact_Icc) hQ hsub hfib
  have himg : Q '' squarePiece (Ico 0 1) a b a b =
      Q '' Ioo (-1) 1 ×ˢ Ioo (-1) 1 ∪ Q '' Ioo a b ×ˢ {-1} := by
    rw [hset, image_union]
  let f := ((k.trans q).trans (Homeomorph.setCongr himg)).symm
  have hval : ∀ x, Q (k (f x)).1 = x ∧ (k (f x)).1.2 = 2 * (f x).1.2 - 1 := fun x => by
    refine ⟨?_, hk _⟩
    rw [← hq]
    exact congrArg Subtype.val
      (((k.trans q).trans (Homeomorph.setCongr himg)).apply_symm_apply x)
  refine ⟨f.trans μ, fun x => ?_⟩
  obtain ⟨e1, e2⟩ := hval x
  show -(f x).1.2 / (1 - (f x).1.2) = 0 ↔ _
  rw [div_eq_zero_iff, neg_eq_zero, or_iff_left (by linarith [(f x).2.2.2])]
  refine ⟨fun e => ?_, ?_⟩
  · have e3 : (k (f x)).1.2 = -1 := by rw [e2, e]; norm_num
    exact ⟨(k (f x)).1, ⟨(k (f x)).2.2.2.1 e3, e3⟩, e1⟩
  · rintro ⟨w, ⟨hw, hw'⟩, e⟩
    have hwp : w ∈ squarePiece (Ico 0 1) a b a b := hset ▸ Or.inr ⟨hw, hw'⟩
    have e4 := hfib _ (k (f x)).2 w (hsub hwp) (e1.trans e.symm)
    rw [← e4, mem_singleton_iff.1 hw'] at e2
    linarith

end Surface
