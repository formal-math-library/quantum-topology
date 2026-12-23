/-
The numbers of the wide strips of fine fields.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.CollarDomain
import Canon.Lemmas.SeibergWitten.HeegaardPlug.EdgePlaces
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FineScale
import Canon.Lemmas.SeibergWitten.HeegaardPlug.TurnedCollar
import Canon.Lemmas.SeibergWitten.HeegaardPlug.WideWalls
import Canon.Lemmas.SeibergWitten.VortexSurface.StripSizes

/-!
# The wide strips of fine fields

The wide strip of a disc in the plug has numbers that come from the scale of the fine fields, from
the height of the barriers on the handles, and from the strength of the field. So they are chosen in
the order that the estimates on wide strips need. They are the same for all discs, since the axes of
the handles are chosen first.

## Main definitions

* `SeibergWitten.HeegaardPlug.FineScale.strip`: the place on the ray where the wide strips end.
* `SeibergWitten.HeegaardPlug.FineScale.axis`: the axes of the handles.
* `SeibergWitten.HeegaardPlug.AlignedField.rayPlace`: the places of the wide strip on the rays.
* `SeibergWitten.HeegaardPlug.AlignedField.IsStripSize N s Z`: the numbers of the wide strips over
  the fine field `N` with the scale `s`.

## Main results

* `SeibergWitten.HeegaardPlug.AlignedField.exists_isStripSize`: these numbers exist.
* `SeibergWitten.HeegaardPlug.AlignedField.eventually_sum_rayPlace_le`: the wide strips are short.
* `SeibergWitten.HeegaardPlug.holdsWithScale_of_holdsForStrips`: what holds for wide strips holds
  for those of fine fields.
-/

open Filter SeibergWitten.VortexSurface Topology
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

section Scale

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ} {w d : ℝ}

instance : Inhabited (EdgeAxis w d) := ⟨0, 0, 0, 0⟩

/-- The place on the ray of a handle where the wide strips end. Nothing moves before it. -/
def FineScale.strip (s : FineScale w d) : ℝ := s.start + 5 * s.room / 8

/-- There is room for a barrier that begins where the strips end. -/
theorem FineScale.hasLongRay_strip (s : FineScale w d) (h : 156 ≤ s.room) :
    s.handle.HasLongRay 9 (s.start + s.room / 2 + 3 / 2) s.strip s.right :=
  have h' := s.hasLongRay
  { one_le := by linarith [h'.one_le]
    nine_le := le_rfl
    add_le := by rw [strip]; linarith
    lt := by rw [strip]; linarith [h'.add_le, h'.lt]
    add_le_tubeLength := by linarith [h'.add_le_tubeLength]
    speed_eq := fun t ht => h'.speed_eq t (by linarith)
    rate_eq_of_le := fun t ht => h'.rate_eq_of_le t (by linarith) }

/-- The axes of the handles, one choice for the surfaces of all discs. -/
def FineScale.axis (s : FineScale w d) (o : Manifold.Orientation (𝓡 3) M) (ι : S → M)
    (a b : Fin g → Circle → S) (c : OpenPartialHomeomorph S ℂ) (T L : ℝ) :
    Fin g ⊕ Fin g → EdgeAxis w d :=
  Classical.epsilon fun A => (∀ i j, (A i).point = (A j).point) ∧ ∀ j, (A j).IsCommon o ι a b c T L
    s.handle (s.start + s.room / 2 + 3 / 2) s.strip s.right j

theorem FineScale.isCommon_axis [T2Space M] [RiemannSurface S] (s : FineScale w d)
    (h : 156 ≤ s.room) (hw : 0 < w) (hd : 2 < d) (o : Manifold.Orientation (𝓡 3) M) (ι : S → M)
    (a b : Fin g → Circle → S) (c : OpenPartialHomeomorph S ℂ) (T L : ℝ) :
    (∀ i j, (s.axis o ι a b c T L i).point = (s.axis o ι a b c T L j).point) ∧
      ∀ j, (s.axis o ι a b c T L j).IsCommon o ι a b c T L s.handle
        (s.start + s.room / 2 + 3 / 2) s.strip s.right j :=
  Classical.epsilon_spec ((s.hasLongRay_strip h).exists_isCommon hw hd o ι a b c T L)

end Scale

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {T L : ℝ} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ}

section Field

variable {thin : Set (S × ℝ)} {w d : ℝ} {F : PlugField o ι a b c thin T L} {A : Set M}
  {H : Handle w d} {ε δ μ B : ℝ} (N : AlignedField F A H P ν ε δ μ B) (s : FineScale w d)

/-- The places of the wide strip over the points `r` of the rays, as distances from the edges. -/
def AlignedField.rayPlace (r : ℝ) : Fin g ⊕ Fin g → ℝ :=
  N.axisPlace fun j => Function.invFun (s.axis o ι a b c T L j).point r

/-- The numbers `Z` are those of the wide strips over the fine field `N` with the scale `s`. Only
the bounds are free. -/
structure AlignedField.IsStripSize (Z : StripSize g) : Prop where
  M_eq : Z.M = s.bound
  K₁_eq : Z.K₁ = 3 * (2 * s.bound + 1)
  c_eq : Z.c = 1 - 2 * ε
  ℓ_eq : Z.ℓ = ε * δ / 40
  r_eq : Z.r = 4 * μ
  two_mul_h : 2 * Z.h = ∫ t in s.left..s.right, H.rate t
  α_eq : Z.α = -(∑ j, |N.rayPlace s s.strip j| + 4 * μ)
  β_eq : Z.β = 1 - Z.α
  p_eq : Z.p = edgePlaces (N.axisPlace 0)
  p₁_eq : Z.p₁ = edgePlaces (N.rayPlace s (s.right + s.room / 4))
  q_eq : Z.q = edgePlaces (N.rayPlace s s.right)
  q'_eq : Z.q' = edgePlaces (N.rayPlace s s.strip)

/-- The points of the rays in the coordinate of the axis. -/
theorem FineScale.point_invFun [T2Space M] [RiemannSurface S] (h : 156 ≤ s.room) (hw : 0 < w)
    (hd : 2 < d) {r : ℝ} (hr : r ≤ s.handle.tubeLength - 1 / 2) (j : Fin g ⊕ Fin g) :
    let γ := (s.axis o ι a b c T L j).point
    γ (Function.invFun γ r) = r ∧ Function.invFun γ r ≤ 0 := by
  intro γ
  have hA := (s.isCommon_axis h hw hd o ι a b c T L).2 j
  obtain ⟨τ, hτ0, hτ⟩ := hA.exists_point
  have h1 : γ (τ + (r - (s.handle.tubeLength - 1 / 2))) = r :=
    ((hA.ray (.refl _ _ _) τ hτ.le).2.2.2 (τ + (r - (s.handle.tubeLength - 1 / 2)))
      (by linarith)).trans (by rw [hτ]; ring)
  have h2 : γ (Function.invFun γ r) = r := Function.invFun_eq ⟨_, h1⟩
  exact ⟨h2, hA.strictMono.le_iff_le.1 (h2.trans_le (hr.trans (hτ.symm.trans_le
    (hA.strictMono.monotone hτ0))))⟩

/-- The points of the rays have their places on the wide strip. -/
theorem AlignedField.point_rayPlace [T2Space M] [RiemannSurface S] (h : 156 ≤ s.room) (hw : 0 < w)
    (hd : 2 < d) (hε : ε < 1 / 2) (hμ : μ ≠ 0) {r : ℝ} (hr : r ≤ s.handle.tubeLength - 1 / 2)
    (j : Fin g ⊕ Fin g) :
    (s.axis o ι a b c T L j).point ((N.delay j + (1 - 2 * ε) * N.rayPlace s r j) / μ) = r := by
  convert (s.point_invFun (o := o) (ι := ι) (a := a) (b := b) (c := c) (T := T) (L := L) h hw hd hr
    j).1 using 2
  have : 1 - 2 * ε ≠ 0 := by linarith
  rw [rayPlace, axisPlace]
  field_simp
  ring

/-- **There are wide strips** with given bounds. -/
theorem AlignedField.exists_isStripSize [T2Space M] [RiemannSurface S] (h : 156 ≤ s.room)
    (hs : 0 < s.bound) (hw : 0 < w) (hd : 2 < d) (hε : ε < 1 / 2) (hμ : 0 < μ) (k : StripBounds)
    (hk : k.ℓ = ε * δ / 40) :
    ∃ Z : StripSize g, Z.toStripBounds = k ∧ N.IsStripSize s Z := by
  have h1 := s.hasLongRay.add_le_tubeLength
  have hle (j : Fin g ⊕ Fin g) : N.rayPlace s (s.right + s.room / 4) j ≤ N.axisPlace 0 j := by
    have h2 := (s.point_invFun (o := o) (ι := ι) (a := a) (b := b) (c := c) (T := T) (L := L) h hw
      hd (r := s.right + s.room / 4) (by linarith) j).2
    rw [rayPlace, axisPlace, axisPlace]
    gcongr
    · linarith
    · exact h2
  refine ⟨{ k with
    r := 4 * μ
    α := -(∑ j, |N.rayPlace s s.strip j| + 4 * μ)
    β := 1 + (∑ j, |N.rayPlace s s.strip j| + 4 * μ)
    h := (∫ t in s.left..s.right, H.rate t) / 2
    c := 1 - 2 * ε
    M := s.bound
    K₁ := 3 * (2 * s.bound + 1)
    p := edgePlaces (N.axisPlace 0)
    p₁ := edgePlaces (N.rayPlace s (s.right + s.room / 4))
    q := edgePlaces (N.rayPlace s s.right)
    q' := edgePlaces (N.rayPlace s s.strip)
    r_pos := by positivity
    c_pos := by linarith
    M_pos := hs
    le := fun j => ⟨hle (.inr j), sub_le_sub_left (hle (.inl j)) 1⟩ }, rfl,
    ⟨rfl, rfl, rfl, hk, rfl, by ring, rfl, by ring, rfl, rfl, rfl, rfl⟩⟩

/-- **The wide strips are short**, if the field is strong. -/
theorem AlignedField.eventually_sum_rayPlace_le (hd : 0 ≤ d) (hε : ε < 1 / 4) (hδ : 0 < δ)
    (hν : ∀ j, IsSqueeze w δ (P j) (ν j)) {L₀ : ℝ} (hL : 0 < L₀) :
    ∀ᶠ μ in 𝓝[>] 0, ∀ {A : Set M} {H : Handle w d} {B : ℝ} (N : AlignedField F A H P ν ε δ μ B),
      H.stretch = s.handle.stretch → ∑ j, |N.rayPlace s s.strip j| + 4 * μ ≤ L₀ := by
  set τ : Fin g ⊕ Fin g → ℝ := fun j => Function.invFun (s.axis o ι a b c T L j).point s.strip
  set k : ℝ := Fintype.card (Fin g ⊕ Fin g) + 1 with hk
  have hk0 : 0 < k := by positivity
  have h1 : ∀ᶠ μ in 𝓝[>] (0 : ℝ), (∀ j, 4 * (|τ j| * μ) < L₀ / k) ∧ 4 * μ < L₀ / k := by
    refine (eventually_all.2 fun j => Tendsto.eventually_lt_const (v := 0) (by positivity) ?_).and
      (Tendsto.eventually_lt_const (v := 0) (by positivity) ?_) <;>
    exact (Continuous.tendsto' (by fun_prop) 0 _ (by simp)).mono_left nhdsWithin_le_nhds
  filter_upwards [h1, eventually_delay_le (F := F) (ε := ε) hδ hν s.handle
    (by positivity : 0 < L₀ / k / 4), self_mem_nhdsWithin] with μ h1 hdelay hμ A H B N hH
  replace hμ : 0 < μ := hμ
  have h2 (j : Fin g ⊕ Fin g) : |N.rayPlace s s.strip j| ≤ L₀ / k := by
    have h3 : |N.delay j| ≤ L₀ / k / 4 := by
      rw [abs_of_nonneg (N.delay_pos hμ hd j).le]
      exact hdelay N hH j
    rw [rayPlace, axisPlace, abs_div, abs_of_pos (by linarith : 0 < 1 - 2 * ε),
      div_le_iff₀ (by linarith)]
    have h4 := abs_sub (μ * τ j) (N.delay j)
    rw [abs_mul, abs_of_pos hμ] at h4
    have h5 : 0 < L₀ / k := by positivity
    have h6 := h1.1 j
    refine h4.trans ?_
    nlinarith
  have h3 := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => h2 j
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h3
  have h5 : (Fintype.card (Fin g ⊕ Fin g) : ℝ) * (L₀ / k) + L₀ / k = L₀ := by
    field_simp
    exact hk.symm
  linarith [h1.2]

end Field

/-- **What holds for wide strips holds for those of fine fields.** The bounds `B n s` of the strips
do not depend on the bound of the scale `s`. -/
theorem holdsWithScale_of_holdsForStrips {thin : ℕ → Set (S × ℝ)}
    {F : ∀ n, PlugField o ι a b c (thin n) T L} {w : ℝ} {A : ℕ → Set M} {ε δ : ℕ → ℝ} {δ₀ : ℝ}
    (hA : IsAligning F w A P ν ε δ δ₀)
    {Q : StripSize g → (Fin g → ℝ → ℝ) → (ℂ → ℝ) → Set ℂ → Prop} (hQ : ∀ B, HoldsForStrips B Q)
    (B : ℕ → ∀ {d : ℝ}, FineScale w d → StripBounds)
    (hB : ∀ (n : ℕ) {d : ℝ} (s : FineScale w d) (K : ℝ), B n { s with bound := K } = B n s) :
    HoldsWithScale F w A P ν ε δ fun {n _ _ _ _} s _ N => ∀ Z : StripSize g,
      Z.toStripBounds = B n s → N.IsStripSize s Z → Z.HoldsForCuts (Q Z) := by
  refine .of_isFlat ⟨0, 0, 1, one_pos, fun l d H a₀ a₁ b₁ _ hd hH _ _ => ?_⟩
  filter_upwards [hA.tendsto.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 4),
    hA.tendsto_right.eventually_lt_const hA.pos] with n hε hδ
  obtain ⟨M₀, h⟩ := hQ (B n ⟨H, l, a₀, a₁, b₁, hH, 0⟩)
  filter_upwards [eventually_ge_atTop M₀] with K hK
  set s : FineScale w d := ⟨H, l, a₀, a₁, b₁, hH, K⟩ with hs
  obtain ⟨L₀, h₀, r₀, hL, hr, h⟩ := h K (3 * (2 * K + 1)) hK
  filter_upwards [eventually_ge_atTop (2 * h₀)] with α hα H' hH' hα'
  refine .of_forall fun _ => .of_forall fun _ => ?_
  filter_upwards [AlignedField.eventually_sum_rayPlace_le (F := F n) s hd hε (hA.pos_right n)
    (fun j => (hA.isSqueeze j).mono hδ.le) hL, Ioo_mem_nhdsGT (by positivity : 0 < r₀ / 4)]
    with μ hsum hμ N _ Z hZB hZ
  replace hsum := hsum N hH'.stretch_eq
  have h0 : 0 ≤ ∑ j, |N.rayPlace s s.strip j| := Finset.sum_nonneg fun j _ => abs_nonneg _
  have hα1 := hZ.α_eq
  have hβ1 := hZ.β_eq
  have hh := hZ.two_mul_h
  exact h Z (hZB.trans (hB n s 0).symm) hZ.M_eq hZ.K₁_eq ⟨by linarith, by linarith [hμ.1]⟩
    ⟨by linarith [hμ.1], by linarith [hμ.1]⟩ (by linarith) (by linarith [hZ.r_eq, hμ.2])

end SeibergWitten.HeegaardPlug
