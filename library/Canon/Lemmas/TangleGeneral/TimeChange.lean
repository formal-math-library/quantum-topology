import Canon.Bordism.Higher.PBord
import Canon.Lemmas.Bordism.Higher.PBordSimplex
import Canon.Lemmas.Bordism.Higher.IntSimplex
import Canon.Lemmas.Bordism.Higher.Calculus
import Canon.Lemmas.Bordism.Higher.Reparametrize

/-!
# Families of embedded bordisms after an affine change of the last time

A family of embedded bordisms without critical points of the last time is pulled back along maps
`t ↦ R s * t + C s` of that time, where the rate `R` is smooth in the parameter and may vanish.
The pullback is again such a family: at rate one it is the given one, at rate zero the product of
a level with the line.

## Main definitions

* `TangleGeneral.Total.timeChange R C`: the change of the last time on the total space.
* `TangleGeneral.IsTimeChangeInto R C I J`: the change carries the boxes of `J` into those of `I`.
* `TangleGeneral.timeChangeSimplex`: the pulled back family.
-/

open HigherBord Set
open scoped ContDiff

noncomputable section

namespace TangleGeneral

variable {r n d l m : ℕ} {k k' : Fin (d + 1) → ℕ}

/-- The last box coordinate. -/
abbrev lastBox (d : ℕ) : Fin (d + 1) := Fin.last d

/-- The change `t ↦ R s * t + C s` of the last time on the total space. -/
def Total.timeChange (R C : ExtSimplex l → ℝ) (x : Total r (d + 1) l) : Total r (d + 1) l :=
  (x.1, Function.update x.2.1 (lastBox d) (R x.2.2 * x.2.1 (lastBox d) + C x.2.2), x.2.2)

/-- The change of the last time on the ambient space, for extensions of rate and offset. -/
def Ambient.timeChange (R C : (Fin (l + 1) → ℝ) → ℝ) (e : Ambient r (d + 1) l) :
    Ambient r (d + 1) l :=
  (e.1, Function.update e.2.1 (lastBox d) (R e.2.2 * e.2.1 (lastBox d) + C e.2.2), e.2.2)

/-- A change of the last time by smooth functions is smooth. -/
theorem Ambient.contDiff_timeChange {R C : (Fin (l + 1) → ℝ) → ℝ} (hR : ContDiff ℝ ∞ R)
    (hC : ContDiff ℝ ∞ C) :
    ContDiff ℝ ∞ (Ambient.timeChange (r := r) (d := d) R C) := by
  have hs : ContDiff ℝ ∞ fun e : Ambient r (d + 1) l => e.2.2 := contDiff_snd.comp contDiff_snd
  have ht : ∀ i, ContDiff ℝ ∞ fun e : Ambient r (d + 1) l => e.2.1 i := fun i =>
    (contDiff_apply ℝ ℝ i).comp (contDiff_fst.comp contDiff_snd)
  refine contDiff_fst.prodMk (ContDiff.prodMk (contDiff_pi.2 fun i => ?_) hs)
  by_cases hi : i = lastBox d
  · subst hi
    simpa using ((hR.comp hs).mul (ht _)).add (hC.comp hs)
  · simpa [hi] using ht i

/-- The derivative of a change of the last time changes the last time alone. -/
theorem Ambient.fderiv_timeChange {R C : (Fin (l + 1) → ℝ) → ℝ} (hR : ContDiff ℝ ∞ R)
    (hC : ContDiff ℝ ∞ C) (x e : Ambient r (d + 1) l) :
    fderiv ℝ (Ambient.timeChange R C) x e =
      (e.1, Function.update e.2.1 (lastBox d) (R x.2.2 * e.2.1 (lastBox d) +
        (fderiv ℝ R x.2.2 e.2.2 * x.2.1 (lastBox d) + fderiv ℝ C x.2.2 e.2.2)), e.2.2) := by
  let π : Ambient r (d + 1) l →L[ℝ] (Fin (l + 1) → ℝ) :=
    (ContinuousLinearMap.snd ℝ (Fin (d + 1) → ℝ) (Fin (l + 1) → ℝ)).comp
      (ContinuousLinearMap.snd ℝ (Fin r → ℝ) ((Fin (d + 1) → ℝ) × (Fin (l + 1) → ℝ)))
  let τ : Fin (d + 1) → Ambient r (d + 1) l →L[ℝ] ℝ := fun i =>
    (ContinuousLinearMap.proj i).comp
      ((ContinuousLinearMap.fst ℝ (Fin (d + 1) → ℝ) (Fin (l + 1) → ℝ)).comp
        (ContinuousLinearMap.snd ℝ (Fin r → ℝ) ((Fin (d + 1) → ℝ) × (Fin (l + 1) → ℝ))))
  have hRx : HasFDerivAt (fun z : Ambient r (d + 1) l => R z.2.2)
      ((fderiv ℝ R x.2.2).comp π) x :=
    (hR.differentiable (by simp)).differentiableAt.hasFDerivAt.comp x π.hasFDerivAt
  have hCx : HasFDerivAt (fun z : Ambient r (d + 1) l => C z.2.2)
      ((fderiv ℝ C x.2.2).comp π) x :=
    (hC.differentiable (by simp)).differentiableAt.hasFDerivAt.comp x π.hasFDerivAt
  have hlast : HasFDerivAt
      (fun z : Ambient r (d + 1) l => R z.2.2 * z.2.1 (lastBox d) + C z.2.2)
      (R x.2.2 • τ (lastBox d) + x.2.1 (lastBox d) • (fderiv ℝ R x.2.2).comp π +
        (fderiv ℝ C x.2.2).comp π) x :=
    (hRx.mul (τ (lastBox d)).hasFDerivAt).add hCx
  have hmid : HasFDerivAt
      (fun z : Ambient r (d + 1) l =>
        Function.update z.2.1 (lastBox d) (R z.2.2 * z.2.1 (lastBox d) + C z.2.2))
      (ContinuousLinearMap.pi (Function.update τ (lastBox d)
        (R x.2.2 • τ (lastBox d) + x.2.1 (lastBox d) • (fderiv ℝ R x.2.2).comp π +
          (fderiv ℝ C x.2.2).comp π))) x := by
    refine hasFDerivAt_pi.2 fun i => ?_
    by_cases hi : i = lastBox d
    · subst hi
      simpa using hlast
    · simp only [Function.update_of_ne hi]
      exact (τ i).hasFDerivAt
  have h : HasFDerivAt (Ambient.timeChange R C) _ x :=
    hasFDerivAt_fst.prodMk (hmid.prodMk π.hasFDerivAt)
  rw [h.fderiv]
  refine Prod.ext rfl (Prod.ext (funext fun i => ?_) rfl)
  by_cases hi : i = lastBox d
  · subst hi
    simp [τ, π]
    ring
  · simp [τ, hi]

/-- The image in the ambient space of a preimage is the preimage of the image. -/
theorem Total.image_preimage_timeChange {R C : ExtSimplex l → ℝ}
    {R' C' : (Fin (l + 1) → ℝ) → ℝ} (hR : ∀ s : ExtSimplex l, R' s.1 = R s)
    (hC : ∀ s : ExtSimplex l, C' s.1 = C s) (M : Set (Total r (d + 1) l)) :
    Total.toAmbient '' (Total.timeChange R C ⁻¹' M) =
      Ambient.timeChange R' C' ⁻¹' (Total.toAmbient '' M) := by
  ext e
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨_, hx, by simp [Total.toAmbient, Total.timeChange, Ambient.timeChange, hR, hC]⟩
  · rintro ⟨y, hy, hye⟩
    have h3 : y.2.2.1 = e.2.2 := congrArg (fun z : Ambient r (d + 1) l => z.2.2) hye
    refine ⟨(e.1, e.2.1, y.2.2), ?_, Prod.ext rfl (Prod.ext rfl h3)⟩
    show Total.timeChange R C (e.1, e.2.1, y.2.2) ∈ M
    have h1 : y.1 = e.1 := congrArg Prod.fst hye
    have h2 : y.2.1 = (Ambient.timeChange R' C' e).2.1 :=
      congrArg (fun z : Ambient r (d + 1) l => z.2.1) hye
    have hy' : Total.timeChange R C (e.1, e.2.1, y.2.2) = y := by
      refine Prod.ext h1.symm (Prod.ext ?_ rfl)
      rw [h2]
      simp [Total.timeChange, Ambient.timeChange, ← h3, hR, hC]
    exact hy'.symm ▸ hy

/-- Submersivity onto the times from `i` on passes to the preimage under a change of the last
time of any rate. -/
theorem isSubmersiveOnAt_timeChange {M : Set (Ambient r (d + 1) l)}
    {R C : (Fin (l + 1) → ℝ) → ℝ} (hR : ContDiff ℝ ∞ R) (hC : ContDiff ℝ ∞ C)
    {x : Ambient r (d + 1) l} {i : Fin (d + 1)}
    (h : IsSubmersiveOnAt n M (cutProj r (d + 1) l i) (Submodule.prod ⊤ (simplexDirection l))
      (Ambient.timeChange R C x)) :
    IsSubmersiveOnAt n (Ambient.timeChange R C ⁻¹' M) (cutProj r (d + 1) l i)
      (Submodule.prod ⊤ (simplexDirection l)) x := by
  have hd := fun e => Ambient.fderiv_timeChange (r := r) (d := d) hR hC x e
  refine h.preimage_contDiff (Ambient.contDiff_timeChange hR hC) rfl
    (fun K hK y => ?_) (fun K hK w hw => ?_) fun e he => ?_
  · obtain ⟨a, ha, haw⟩ := hK (fun _ => y.2.1 (lastBox d) -
        (fderiv ℝ R x.2.2 y.2.2 * x.2.1 (lastBox d) + fderiv ℝ C x.2.2 y.2.2), 0)
      ⟨Submodule.mem_top, Submodule.zero_mem _⟩
    have ha0 : a.2.2 = 0 := congrArg Prod.snd haw
    have hal : a.2.1 (lastBox d) = y.2.1 (lastBox d) -
        (fderiv ℝ R x.2.2 y.2.2 * x.2.1 (lastBox d) + fderiv ℝ C x.2.2 y.2.2) :=
      congrFun (congrArg Prod.fst haw) ⟨lastBox d, Fin.le_last i⟩
    refine ⟨(y.1 - a.1, Function.update (y.2.1 - a.2.1) (lastBox d) 0, y.2.2), a, ha, ?_⟩
    rw [hd]
    refine Prod.ext (by simp) (Prod.ext (funext fun j => ?_) (by simp [ha0]))
    by_cases hj : j = lastBox d
    · subst hj
      simp [hal]
    · simp [hj]
  · obtain ⟨a, ha, haw⟩ := hK (fun j => if j.1 = lastBox d then
        R x.2.2 * w.1 ⟨lastBox d, Fin.le_last i⟩ +
          (fderiv ℝ R x.2.2 w.2 * x.2.1 (lastBox d) + fderiv ℝ C x.2.2 w.2) else w.1 j, w.2)
      ⟨Submodule.mem_top, hw.2⟩
    have ha2 : a.2.2 = w.2 := congrArg Prod.snd haw
    have haj : ∀ j : {j // i ≤ j}, a.2.1 j.1 = if j.1 = lastBox d then
        R x.2.2 * w.1 ⟨lastBox d, Fin.le_last i⟩ +
          (fderiv ℝ R x.2.2 w.2 * x.2.1 (lastBox d) + fderiv ℝ C x.2.2 w.2) else w.1 j := fun j =>
      congrFun (congrArg Prod.fst haw) j
    refine ⟨(a.1, Function.update a.2.1 (lastBox d) (w.1 ⟨lastBox d, Fin.le_last i⟩), w.2), ?_,
      Prod.ext (funext fun j => ?_) rfl⟩
    · rw [hd]
      convert ha using 1
      refine Prod.ext rfl (Prod.ext (funext fun j => ?_) ha2.symm)
      by_cases hj : j = lastBox d
      · subst hj
        simp [haj ⟨lastBox d, Fin.le_last i⟩]
      · simp [hj]
    · by_cases hj : j.1 = lastBox d
      · obtain rfl : j = ⟨lastBox d, Fin.le_last i⟩ := Subtype.ext hj
        simp [cutProj]
      · simp [cutProj, hj, haj j]
  · rw [hd] at he
    exact ⟨Submodule.mem_top, he.2⟩

/-- Submersivity onto the last time is submersivity over the parameters. -/
theorem isSubmersiveOnAt_simplexProj_of_last {M : Set (Ambient r (d + 1) l)}
    {x : Ambient r (d + 1) l}
    (h : IsSubmersiveOnAt n M (cutProj r (d + 1) l (lastBox d))
      (Submodule.prod ⊤ (simplexDirection l)) x) :
    IsSubmersiveOnAt n M (simplexProj r (d + 1) l) (simplexDirection l) x :=
  h.mono (LinearMap.snd ℝ ({j : Fin (d + 1) // lastBox d ≤ j} → ℝ) (Fin (l + 1) → ℝ))
    (fun w hw => ⟨(0, w), ⟨Submodule.mem_top, hw⟩, rfl⟩) fun _ hw => hw.2

/-- A family has no critical point of the last time. -/
def IsRegularLast (σ : PBordSimplex r n (d + 1) k l) : Prop :=
  ∀ x ∈ σ.M, IsSubmersiveOnAt (n + l) (Total.toAmbient '' σ.M) (cutProj r (d + 1) l (lastBox d))
    (Submodule.prod ⊤ (simplexDirection l)) x.toAmbient

/-- Smooth rate and offset of a change of the last time which carries the boxes of the intervals
`J` into those of `I` and keeps the earlier intervals. -/
structure IsTimeChangeInto (R C : ExtSimplex l → ℝ)
    (I : ∀ i, IntSimplex (k i) l) (J : ∀ i, IntSimplex (k i) l) : Prop where
  /-- The rate is smooth. -/
  smooth_rate : ExtSimplex.IsSmooth R
  /-- The offset is smooth. -/
  smooth_offset : ExtSimplex.IsSmooth C
  /-- The earlier intervals are the same. -/
  eq_of_ne : ∀ i, i ≠ lastBox d → J i = I i
  /-- The times between the outer ends of the new last intervals go between those of the old. -/
  mapsTo : ∀ (s : ExtSimplex l) (t : ℝ), (J (lastBox d)).a 0 s < t →
    t < (J (lastBox d)).b (Fin.last (k (lastBox d))) s →
      (I (lastBox d)).a 0 s < R s * t + C s ∧
        R s * t + C s < (I (lastBox d)).b (Fin.last (k (lastBox d))) s

variable {R C : ExtSimplex l → ℝ} {I J : ∀ i, IntSimplex (k i) l}

/-- The change carries the new boxes into the old ones. -/
theorem IsTimeChangeInto.mem_boxFamily (h : IsTimeChangeInto R C I J) {x : Total r (d + 1) l}
    (hx : x.2 ∈ boxFamily J) : (Total.timeChange R C x).2 ∈ boxFamily I := fun i => by
  show (I i).a 0 x.2.2 < Function.update x.2.1 (lastBox d) _ i ∧ _
  by_cases hi : i = lastBox d
  · subst hi
    simpa [Total.timeChange] using h.mapsTo x.2.2 _ (hx _).1 (hx _).2
  · simpa [Total.timeChange, hi, ← h.eq_of_ne i hi] using hx i

/-- Changing the last time is continuous. -/
theorem IsTimeChangeInto.continuous (h : IsTimeChangeInto R C I J) :
    Continuous (Total.timeChange R C : Total r (d + 1) l → Total r (d + 1) l) := by
  obtain ⟨R', hR', hRR⟩ := h.smooth_rate
  obtain ⟨C', hC', hCC⟩ := h.smooth_offset
  refine Total.isInducing_toAmbient.continuous_iff.2 ?_
  refine ((Ambient.contDiff_timeChange (r := r) (d := d) hR' hC').continuous.comp
    Total.isInducing_toAmbient.continuous).congr fun x => ?_
  simp [Total.toAmbient, Total.timeChange, Ambient.timeChange, hRR, hCC]

/-- The part over the new boxes of the preimage, in the ambient space, submerses onto the times
from `i` on where the family does. -/
theorem IsTimeChangeInto.isSubmersiveOnAt (h : IsTimeChangeInto R C I J)
    {M : Set (Total r (d + 1) l)} {x : Total r (d + 1) l} (hbox : x.2 ∈ boxFamily J)
    {i : Fin (d + 1)} (hx : IsSubmersiveOnAt n (Total.toAmbient '' M) (cutProj r (d + 1) l i)
      (Submodule.prod ⊤ (simplexDirection l)) (Total.timeChange R C x).toAmbient) :
    IsSubmersiveOnAt n
      (Total.toAmbient '' (Total.timeChange R C ⁻¹' M ∩ Prod.snd ⁻¹' boxFamily J))
      (cutProj r (d + 1) l i) (Submodule.prod ⊤ (simplexDirection l)) x.toAmbient := by
  obtain ⟨R', hR', hRR⟩ := h.smooth_rate
  obtain ⟨C', hC', hCC⟩ := h.smooth_offset
  obtain ⟨W, hWo, hW⟩ := exists_isOpen_ambient_box r J
  rw [Total.image_inter_box _ J hW, Total.image_preimage_timeChange hRR hCC]
  refine (isSubmersiveOnAt_timeChange hR' hC' ?_).inter_open hWo ((hW x).2 hbox)
  convert hx using 1
  simp [Total.toAmbient, Total.timeChange, Ambient.timeChange, hRR, hCC]

/-- A family without critical points of the last time pulled back along a change of that time. -/
def timeChangeSimplex (σ : PBordSimplex r n (d + 1) k l) (hσ : IsRegularLast σ)
    (R C : ExtSimplex l → ℝ) (J : ∀ i, IntSimplex (k i) l)
    (h : IsTimeChangeInto R C σ.I J) : PBordSimplex r n (d + 1) k l where
  I := J
  M := Total.timeChange R C ⁻¹' σ.M ∩ Prod.snd ⁻¹' boxFamily J
  subset_box _ hx := hx.2
  isBounded := σ.isBounded.subset (by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨_, hx.1, rfl⟩)
  isClosed x hx hbox := ⟨σ.isClosed _ ((h.continuous.closure_preimage_subset σ.M)
    (closure_mono inter_subset_left hx)) (h.mem_boxFamily hbox), hbox⟩
  proper K hK hKc := isCompact_inter_preimage_of_isBounded
    (σ.isBounded.subset (by
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨_, hx.1, rfl⟩))
    (fun x hx hbox => ⟨σ.isClosed _ ((h.continuous.closure_preimage_subset σ.M)
      (closure_mono inter_subset_left hx)) (h.mem_boxFamily hbox), hbox⟩) hK hKc
  submersion x hx :=
    isSubmersiveOnAt_simplexProj_of_last (h.isSubmersiveOnAt hx.2 (hσ _ hx.1))
  cut_submersive i j x hx h1 h2 := by
    by_cases hi : i = lastBox d
    · subst hi
      exact h.isSubmersiveOnAt hx.2 (hσ _ hx.1)
    · refine h.isSubmersiveOnAt hx.2 (σ.cut_submersive i j _ hx.1 ?_ ?_)
      · simpa [Total.timeChange, hi, h.eq_of_ne i hi] using h1
      · simpa [Total.timeChange, hi, h.eq_of_ne i hi] using h2

/-- The pullback has no critical point of the last time. -/
theorem isRegularLast_timeChangeSimplex (σ : PBordSimplex r n (d + 1) k l) (hσ : IsRegularLast σ)
    (h : IsTimeChangeInto R C σ.I J) : IsRegularLast (timeChangeSimplex σ hσ R C J h) :=
  fun _ hx => h.isSubmersiveOnAt hx.2 (hσ _ hx.1)

end TangleGeneral
