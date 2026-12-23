/-
Properties of the aligned fields with long handles, high barriers and thin strips.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Barrier
import Canon.Lemmas.SeibergWitten.HeegaardPlug.DiscSetting
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FieldPath
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LevelSequence
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Shrinking
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SmallVolume
import Canon.Lemmas.SeibergWitten.HeegaardPlug.UniformProduct

/-!
# Fine fields

The aligned fields of a thinning sequence depend on many choices, which are made one after another:
small flat balls about the zeros, long handles with a long ray, a field of the plug with thin
handles, a high barrier on the ray, thin strips in which the field moves, and at last small handles.
A property holds for all fine fields if each of these choices has to be large or small enough,
depending on those before. In the flat balls fine fields have barriers behind the pages.

## Main definitions

* `SeibergWitten.HeegaardPlug.IsAligning F w A P ν ε δ δ₀`: what the aligned fields share.
* `SeibergWitten.HeegaardPlug.AlignedField.HasBarrier N r δ₁ ℓ ρ φ κ K C`: `N` has a barrier in the
  flat balls, and a small volume.
* `SeibergWitten.HeegaardPlug.HoldsInBalls F w A P ν ε δ r δ₁ Q`: the property `Q` holds for all
  fine fields with barriers in balls of radius `r`.
* `SeibergWitten.HeegaardPlug.HoldsForFineFields F w A P ν ε δ Q`: it holds for all fine fields.
* `SeibergWitten.HeegaardPlug.AlignedField.IsFitting N n`: the direction `n` is constant on the
  handles and near the short orbit.
* `SeibergWitten.HeegaardPlug.AlignedField.IsStar N η x' G G₀ Q`: the field of the plug and the
  fields that lead some lines to the handles.

## Main results

* `SeibergWitten.HeegaardPlug.IsAligning.delay_eq`: the necks of a fine field are equally long.
* `SeibergWitten.HeegaardPlug.HoldsForFineFields.of_isFlat`: properties that need no barriers.
* `SeibergWitten.HeegaardPlug.HoldsForFineFields.of_hasSmallVolume`: the volume is small.
* `SeibergWitten.HeegaardPlug.HoldsForFineFields.and`: two properties.
* `SeibergWitten.HeegaardPlug.HoldsForFineFields.finite_forall`: finitely many properties.
-/

open Complex Filter Manifold Metric MonopoleFloer FurtherProofs.MonopoleKnot Set Topology
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug

section

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : ℕ → Set (S × ℝ)} {T L w : ℝ}

/-- What the aligned fields of a thinning sequence share: the sets `A n` where they differ from it,
the collars `P` of the curves with their squeezes `ν`, and the distances `ε n` and `δ n`. The
collars are given by the zeros of the field, and in the end all squeezes are the same. -/
structure IsAligning (F : ∀ n, PlugField o ι a b c (thin n) T L) (w : ℝ) (A : ℕ → Set M)
    (P : Fin g ⊕ Fin g → ℂ → S) (ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ) (ε δ : ℕ → ℝ) (δ₀ : ℝ) : Prop
    extends IsShrinking F A where
  pos_left (n : ℕ) : 0 < ε n
  pos_right (n : ℕ) : 0 < δ n
  tendsto : Tendsto ε atTop (𝓝 0)
  tendsto_right : Tendsto δ atTop (𝓝 0)
  eventually_isProductAt : ∀ᶠ n in atTop, ∀ q ∈ (F 0).page.source, q.2 ∈ Ioo (1 + ε n) (2 - ε n) →
    (F 0).page q ∉ A n ∧ (F n).IsProductAt (F 0).height (F 0).page q
  pos : 0 < δ₀
  isCollar (j : Fin g ⊕ Fin g) : IsCollar (range (Sum.elim a b j)) w δ₀ (P j)
  notMem (j : Fin g ⊕ Fin g) (z : ℂ) (hz : |z.im| < δ₀) : P j z ∉ c.symm '' closedBall 0 1
  exists_hasCollar : ∃ r > 0, ∀ j, (F 0).HasCollar (zeroSign j) w r r
    (Sum.elim (F 0).lower (F 0).upper j) (range (Sum.elim a b j)) (P j)
  isSqueeze (j : Fin g ⊕ Fin g) : IsSqueeze w δ₀ (P j) (ν j)
  exists_eq_exp : ∃ k : ℝ, 0 < k ∧ ∀ j z t, |z.im| < δ₀ → 1 ≤ t →
    ν j (z, t) = k * Real.exp (-2 * t) * I

/-- The handles of `N` lie in the flat balls `φ`, and in the balls of radius `r` there is a barrier
behind the pages. The volume is at most that of the plug and one. -/
def AlignedField.HasBarrier {thin : Set (S × ℝ)} {F : PlugField o ι a b c thin T L} {A : Set M}
    {d : ℝ} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ}
    {ε δ μ B : ℝ} (N : AlignedField F A H P ν ε δ μ B) (r δ₁ ℓ ρ : ℝ)
    (φ : Fin g ⊕ Fin g → OpenPartialHomeomorph (ℂ × ℝ) M) (κ K C : ℝ) : Prop :=
  N.IsFlat ρ φ ∧ (∃ e m f α, N.IsBarrier r δ₁ ℓ φ κ K C e m f α) ∧ N.HasSmallVolume

/-- The property `Q` holds for the aligned fields with long necks, long rays, thin handles whose
rate is large on the rays, and thin strips, in this order, if they have barriers in the flat balls
of radius `r`. The number `n` of the field of the plug is chosen after the neck and the ray. -/
def HoldsInBalls (F : ∀ n, PlugField o ι a b c (thin n) T L) (w : ℝ) (A : ℕ → Set M)
    (P : Fin g ⊕ Fin g → ℂ → S) (ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ) (ε δ : ℕ → ℝ) (r δ₁ : ℝ)
    (Q : ∀ {n : ℕ} {d : ℝ} {H : Handle w d} {μ B : ℝ}, ℝ →
      AlignedField (F n) (A n) H P ν (ε n) (δ n) μ B → Prop) : Prop :=
  ∃ l₀ d₀ ε₀ : ℝ, 0 < ε₀ ∧ ∀ (l d : ℝ) (H : Handle w d) (a₀ a₁ b₁ : ℝ), l₀ ≤ l → d₀ ≤ d →
    H.HasLongRay l a₀ a₁ b₁ → H.tubeWidth = 1 / 2 → (∀ t, deriv H.speed t ≤ ε₀ * H.rate t) →
    ∀ᶠ n in atTop, ∀ᶠ α in atTop, ∀ H' : Handle w d, H.IsRaised H' a₁ b₁ →
      α ≤ ∫ t in a₁..b₁, H'.rate t → ∀ᶠ B in atTop, ∀ ℓ > 0, ∀ κ > 0, ∀ k > 0,
        ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ᶠ C in atTop, ∀ᶠ μ in 𝓝[>] 0,
          ∀ N : AlignedField (F n) (A n) H' P ν (ε n) (δ n) μ B,
            N.HasBarrier r δ₁ ℓ (F 0).scale (Sum.elim (F 0).lower (F 0).upper) κ (k * μ) C → Q η N

/-- The property `Q` holds for all fine fields. -/
def HoldsForFineFields (F : ∀ n, PlugField o ι a b c (thin n) T L) (w : ℝ) (A : ℕ → Set M)
    (P : Fin g ⊕ Fin g → ℂ → S) (ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ) (ε δ : ℕ → ℝ)
    (Q : ∀ {n : ℕ} {d : ℝ} {H : Handle w d} {μ B : ℝ}, ℝ →
      AlignedField (F n) (A n) H P ν (ε n) (δ n) μ B → Prop) : Prop :=
  ∀ᶠ r in 𝓝[>] 0, ∀ᶠ δ₁ in 𝓝[>] 0, HoldsInBalls F w A P ν ε δ r δ₁ Q

variable {F : ∀ n, PlugField o ι a b c (thin n) T L} {A : ℕ → Set M}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ : ℕ → ℝ} {r δ₁ : ℝ}
  {Q Q' : ∀ {n : ℕ} {d : ℝ} {H : Handle w d} {μ B : ℝ}, ℝ →
    AlignedField (F n) (A n) H P ν (ε n) (δ n) μ B → Prop}

theorem IsAligning.eventually_le {δ₀ : ℝ} (h : IsAligning F w A P ν ε δ δ₀) :
    ∀ᶠ n in atTop, δ n ≤ δ₀ :=
  h.tendsto_right.eventually_le_const h.pos

/-- The necks of a fine field are equally long. -/
theorem IsAligning.delay_eq {δ₀ : ℝ} (h : IsAligning F w A P ν ε δ δ₀) {n : ℕ} {d μ B : ℝ}
    {H : Handle w d} (N : AlignedField (F n) (A n) H P ν (ε n) (δ n) μ B) (hμ : 0 < μ)
    (i j : Fin g ⊕ Fin g) : N.delay i = N.delay j := by
  obtain ⟨k, hk, hν⟩ := h.exists_eq_exp
  have key (j : Fin g ⊕ Fin g) : k * Real.exp (-2 * ((N.delay j - μ * (d + 1)) / μ)) =
      μ ^ 2 * H.stretch (d + 1) ^ 2 := by
    have h1 := N.lt_delay j
    have h2 := N.turn_eq j 0 (N.delay j - μ * (d + 1)) (by simpa using h.pos_right n)
      ⟨by linarith, le_rfl⟩
    rw [hν j 0 _ (by simpa using h.pos) ((one_le_div hμ).2 (by linarith)), sub_sub_cancel,
      mul_div_cancel_left₀ _ hμ.ne'] at h2
    exact_mod_cast mul_right_cancel₀ I_ne_zero h2
  have h1 := Real.exp_injective (mul_left_cancel₀ hk.ne' ((key i).trans (key j).symm))
  have h2 := (div_left_inj' hμ.ne').1 (mul_left_cancel₀ (by norm_num) h1)
  linarith

/-- **Properties that need no barriers**. -/
theorem HoldsForFineFields.of_isFlat (h : ∃ l₀ d₀ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ (l d : ℝ) (H : Handle w d) (a₀ a₁ b₁ : ℝ), l₀ ≤ l → d₀ ≤ d → H.HasLongRay l a₀ a₁ b₁ →
        H.tubeWidth = 1 / 2 → (∀ t, deriv H.speed t ≤ ε₀ * H.rate t) →
        ∀ᶠ n in atTop, ∀ᶠ α in atTop, ∀ H' : Handle w d, H.IsRaised H' a₁ b₁ →
          α ≤ ∫ t in a₁..b₁, H'.rate t → ∀ᶠ B in atTop, ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ᶠ μ in 𝓝[>] 0,
            ∀ N : AlignedField (F n) (A n) H' P ν (ε n) (δ n) μ B,
              N.IsFlat (F 0).scale (Sum.elim (F 0).lower (F 0).upper) → Q η N) :
    HoldsForFineFields F w A P ν ε δ Q := by
  obtain ⟨l₀, d₀, ε₀, hε₀, h⟩ := h
  refine .of_forall fun r => .of_forall fun δ₁ => ⟨l₀, d₀, ε₀, hε₀, ?_⟩
  intro l d H a₀ a₁ b₁ hl hd hH hw hs
  filter_upwards [h l d H a₀ a₁ b₁ hl hd hH hw hs] with n h
  filter_upwards [h] with α h H' hH' hα
  filter_upwards [h H' hH' hα] with B h ℓ _ κ _ k _
  filter_upwards [h] with η h
  exact .of_forall fun C => h.mono fun μ h N hN => h N hN.1

/-- **The volume of fine fields** is small. -/
theorem HoldsInBalls.of_hasSmallVolume
    (h : HoldsInBalls F w A P ν ε δ r δ₁ fun η N => N.HasSmallVolume → Q η N) :
    HoldsInBalls F w A P ν ε δ r δ₁ Q := by
  obtain ⟨l, d, ε, hε, h⟩ := h
  refine ⟨l, d, ε, hε, fun L D H a₀ a₁ b₁ hL hD hH hw hs => ?_⟩
  filter_upwards [h L D H a₀ a₁ b₁ hL hD hH hw hs] with n h
  filter_upwards [h] with α h H' hH' hα
  filter_upwards [h H' hH' hα] with B h ℓ hℓ κ hκ k hk
  filter_upwards [h ℓ hℓ κ hκ k hk] with η h
  filter_upwards [h] with C h
  filter_upwards [h] with μ h N hN using h N hN hN.2.2

/-- **The volume of fine fields** is small. -/
theorem HoldsForFineFields.of_hasSmallVolume
    (h : HoldsForFineFields F w A P ν ε δ fun η N => N.HasSmallVolume → Q η N) :
    HoldsForFineFields F w A P ν ε δ Q :=
  Eventually.mono h fun _ h => h.mono fun _ h => h.of_hasSmallVolume

/-- Weaker properties. -/
theorem HoldsInBalls.mono (h : HoldsInBalls F w A P ν ε δ r δ₁ Q)
    (hQ : ∀ {n d} {H : Handle w d} {μ B : ℝ} (η)
      (N : AlignedField (F n) (A n) H P ν (ε n) (δ n) μ B),
        N.IsFlat (F 0).scale (Sum.elim (F 0).lower (F 0).upper) → Q η N → Q' η N) :
    HoldsInBalls F w A P ν ε δ r δ₁ Q' := by
  obtain ⟨l, d, ε, hε, h⟩ := h
  refine ⟨l, d, ε, hε, fun L D H a₀ a₁ b₁ hL hD hH hw hs => ?_⟩
  filter_upwards [h L D H a₀ a₁ b₁ hL hD hH hw hs] with n h
  filter_upwards [h] with α h H' hH' hα
  filter_upwards [h H' hH' hα] with B h ℓ hℓ κ hκ k hk
  filter_upwards [h ℓ hℓ κ hκ k hk] with η h
  filter_upwards [h] with C h
  filter_upwards [h] with μ h N hN using hQ η N hN.1 (h N hN)

/-- Weaker properties. -/
theorem HoldsForFineFields.mono (h : HoldsForFineFields F w A P ν ε δ Q)
    (hQ : ∀ {n d} {H : Handle w d} {μ B : ℝ} (η)
      (N : AlignedField (F n) (A n) H P ν (ε n) (δ n) μ B),
        N.IsFlat (F 0).scale (Sum.elim (F 0).lower (F 0).upper) → Q η N → Q' η N) :
    HoldsForFineFields F w A P ν ε δ Q' :=
  Eventually.mono h fun _ h => h.mono fun _ h => h.mono hQ

/-- **Finitely many properties** hold at once, with barriers in the same balls. -/
theorem HoldsInBalls.finite_forall {J : Type*} [Finite J]
    {Q : J → ∀ {n : ℕ} {d : ℝ} {H : Handle w d} {μ B : ℝ}, ℝ →
      AlignedField (F n) (A n) H P ν (ε n) (δ n) μ B → Prop}
    (h : ∀ j, HoldsInBalls F w A P ν ε δ r δ₁ (Q j)) :
    HoldsInBalls F w A P ν ε δ r δ₁ fun η N => ∀ j, Q j η N := by
  choose l d e he h using h
  obtain ⟨l₀, hl⟩ := Finite.exists_le l
  obtain ⟨d₀, hd⟩ := Finite.exists_le d
  obtain ⟨e₀, he₀, he0⟩ := ((eventually_all.2 fun j => (eventually_le_nhds (he j)).filter_mono
    nhdsWithin_le_nhds).and (self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0))).exists
  refine ⟨l₀, d₀, e₀, he0, fun L D H a₀ a₁ b₁ hL hD hH hw hs => ?_⟩
  have hs' (j : J) (t : ℝ) : deriv H.speed t ≤ e j * H.rate t :=
    (hs t).trans (mul_le_mul_of_nonneg_right (he₀ j)
      (by linarith [(H.isRayProfile.deriv_mem_Icc t).1, (H.isRayProfile.deriv_mem_Icc t).2]))
  filter_upwards [eventually_all.2 fun j => h j L D H a₀ a₁ b₁ ((hl j).trans hL) ((hd j).trans hD)
    hH hw (hs' j)] with n h1
  filter_upwards [eventually_all.2 h1] with α h2 H' hH' hα
  filter_upwards [eventually_all.2 fun j => h2 j H' hH' hα] with B h3 ℓ hℓ κ hκ k hk
  filter_upwards [eventually_all.2 fun j => h3 j ℓ hℓ κ hκ k hk] with η h4
  filter_upwards [eventually_all.2 h4] with C h5
  filter_upwards [eventually_all.2 h5] with μ h6 N hN j using h6 j N hN

/-- **Finitely many properties of fine fields** hold at once. -/
theorem HoldsForFineFields.finite_forall {J : Type*} [Finite J]
    {Q : J → ∀ {n : ℕ} {d : ℝ} {H : Handle w d} {μ B : ℝ}, ℝ →
      AlignedField (F n) (A n) H P ν (ε n) (δ n) μ B → Prop}
    (h : ∀ j, HoldsForFineFields F w A P ν ε δ (Q j)) :
    HoldsForFineFields F w A P ν ε δ fun η N => ∀ j, Q j η N :=
  (eventually_all.2 h).mono fun _ h => (eventually_all.2 h).mono fun _ => .finite_forall

/-- **Two properties** hold at once, with barriers in the same balls. -/
theorem HoldsInBalls.and (h : HoldsInBalls F w A P ν ε δ r δ₁ Q)
    (h' : HoldsInBalls F w A P ν ε δ r δ₁ Q') :
    HoldsInBalls F w A P ν ε δ r δ₁ fun η N => Q η N ∧ Q' η N :=
  (finite_forall (J := Bool) (Q := fun j => Bool.rec Q' Q j) (Bool.rec h' h)).mono
    fun _ _ _ h => ⟨h true, h false⟩

/-- **Two properties of fine fields** hold at once. -/
theorem HoldsForFineFields.and (h : HoldsForFineFields F w A P ν ε δ Q)
    (h' : HoldsForFineFields F w A P ν ε δ Q') :
    HoldsForFineFields F w A P ν ε δ fun η N => Q η N ∧ Q' η N := by
  filter_upwards [h, h'] with r h h'
  filter_upwards [h, h'] with δ₁ h h' using h.and h'

end

section

variable {M : Type} {S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ}
  (N : AlignedField F A H P ν ε δ μ B)

/-- The direction `n` has length one, and it is constant on the handles of `N` and near the short
orbit. -/
structure AlignedField.IsFitting (n : M → Fin 3 → ℝ) : Prop where
  dotProduct_self (y : M) : n y ⬝ᵥ n y = 1
  exists_eq (j : Fin g ⊕ Fin g) : ∃ n₀, ∀ y ∈ (N.handle j).target, n y = n₀
  eq_of_mem_short (y : M) (hy : y ∈ F.short.image F.short.radius) : n y = ![-1, 0, 0]

/-- The fields `G x` lead the lines `x' x` to the handles, and the field `G₀` has the form of the
plug `F`. All have the frame of the aligned field `N`. The data `Q` for `G₀` have a direction that
is constant on the handles. -/
structure AlignedField.IsStar [CompactSpace M] [T2Space M] {J : Type*} (η : ℝ)
    (x' : J → Fin g ⊕ Fin g → ℝ) (G : J → ExactField o) (G₀ : ExactField o) (Q : DataPath M) :
    Prop where
  isStill (x : J) : N.IsStill η (x' x) (G x)
  frame_eq : G₀.frame = N.frame
  form_eq : G₀.form = F.form
  isFieldPath : IsFieldPath Q G₀
  isFitting : N.IsFitting Q.direction

end

end SeibergWitten.HeegaardPlug
