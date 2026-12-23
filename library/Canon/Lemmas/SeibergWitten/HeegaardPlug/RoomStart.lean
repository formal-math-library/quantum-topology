/-
Approximate solutions along the surfaces that have room for an exchange of two copies.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ExchangeSides
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RayPairs
import Canon.Lemmas.SeibergWitten.VortexEnd.CarriedStarts

/-!
# Approximate solutions in common handles

Two surfaces in a plug have the same vortices near the rays of two handles of the same kind, if the
spinors have the same direction there. So approximate solutions along one of them may be carried to
the handles of the other one.

## Main definition

* `SeibergWitten.HeegaardPlug.AlignedField.RoomStart`: approximate solutions, with the surface.

## Main results

* `SeibergWitten.HeegaardPlug.AlignedField.RoomStart.exists_norm_sub_le`: the pairs of two surfaces
  are close to each other.
* `SeibergWitten.HeegaardPlug.AlignedField.RoomStart.exists_isNearSlices`: near the zeros of the
  field, carried pairs are near the solutions on the planes.
-/

open Filter Manifold Metric FurtherProofs.MonopoleKnot Set Topology
open SeibergWitten.LargeField SeibergWitten.VortexEnd SeibergWitten.VortexLine
open SeibergWitten.VortexSurface SeibergWitten.ZeroLine
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- The coordinates of a point in a box about the ray. -/
private theorem mem_of_mem_rayBox {σ μ r r' ε : ℝ} (hσ : σ = 1 ∨ σ = -1) (hμ : 0 < μ) {p : ℝ × ℂ}
    (hp : p ∈ rayBox σ μ r r' ε) :
    let x := spacePoint ((σ * p.1 + p.2.re * Complex.I) / μ, σ * p.2.im / μ)
    x 0 ∈ Ioo r r' ∧ x 1 ^ 2 + x 2 ^ 2 < ε ^ 2 := by
  obtain ⟨h1, h2⟩ := hp
  have h0 : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have h3 : ((σ * p.1 + p.2.re * Complex.I) / μ : ℂ) = ⟨σ * p.1 / μ, p.2.re / μ⟩ := by
    apply Complex.ext <;> simp
  rw [h3]
  refine ⟨⟨(lt_div_iff₀' hμ).2 h1.1, (div_lt_iff₀' hμ).2 h1.2⟩, ?_⟩
  change (p.2.re / μ) ^ 2 + (σ * p.2.im / μ) ^ 2 < ε ^ 2
  have h4 : ‖p.2‖ ^ 2 < (μ * ε) ^ 2 := pow_lt_pow_left₀ h2 (norm_nonneg _) two_ne_zero
  rw [Complex.sq_norm, Complex.normSq_apply] at h4
  rw [div_pow, div_pow, mul_pow, h0, one_mul, ← add_div, div_lt_iff₀ (by positivity)]
  linarith

variable {M : Type} {S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [TopologicalSpace S]
  [ChartedSpace ℂ S] {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M}
  {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ}

/-- **Approximate solutions along a surface with room** for the exchange of two copies, with all
choices. -/
structure AlignedField.RoomStart (N : AlignedField F A H P ν ε δ μ B) (s : FineScale w d)
    (f : ℂ → ℝ) (ε₁ : ℝ) where
  {e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : M) → TangentSpace (𝓡 3) y}
  {G₁ G₂ : ExactField o}
  {k m n : ℕ}
  {δ₁ η₁ l ε' S r K τ C b d : ℝ}
  /-- The surface. -/
  surface : N.SolvableSurface he u G₁ G₂ k m n δ₁ η₁
  {σ P B : ℝ → M → ℍ[ℝ]}
  {foot : ℝ × M → ℝ × M}
  {D : ℝ → M → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}
  /-- The forms of the approximate solutions. -/
  A : ℝ → ℝ → M → ℍ[ℝ]
  /-- The spinors of the approximate solutions. -/
  φ : ℝ → ℝ → M → ℍ[ℝ]
  hasRoom : surface.HasRoom s
  frame_eq (j : Fin g ⊕ Fin g) (y : M) (hy : y ∈ (N.core (s.right + s.room) j).target) (i : Fin 3) :
    e i y = N.frame i y
  isFitting : N.IsFitting (direction he u)
  four_mul_lt : 4 * r < surface.radius
  ε'_pos : 0 < ε'
  isSection : surface.IsSection l ε' S r σ P B d foot D
  isRaySection : surface.IsRaySection s ε' b σ P B
  areStarts : surface.AreStarts f ε₁ l ε' S r K τ C σ P B A φ

namespace AlignedField.RoomStart

variable {N : AlignedField F A H P ν ε δ μ B} {s : FineScale w d} {f : ℂ → ℝ} {ε₁ : ℝ}
  (Λ Λ' : N.RoomStart s f ε₁) {i j : Fin g ⊕ Fin g}

/-- The coordinates of two handles identify the frames. -/
theorem isFrameIdentification (hμ : 0 < μ) (hB : s.right + s.room ≤ B) (i j : Fin g ⊕ Fin g) :
    IsFrameIdentification Λ.e Λ'.e (N.exchange i j (s.right + s.room)) := by
  refine N.isFrameIdentification_exchange hμ.ne' fun p hp => ?_
  have h1 (Λ : N.RoomStart s f ε₁) (j) : frameMatrix N.isFrame Λ.e (N.handle j p) = 1 :=
    frameMatrix_eq_of_forall_eq_sum_smul N.isFrame fun k => (Λ.frame_eq j _
      ((N.core _ j).map_source (N.source_core hB j ▸ hp)) k).trans <| by
        rw [Finset.sum_eq_single k (fun i _ hi => by rw [Matrix.one_apply_ne hi.symm, zero_smul])
          (by simp), Matrix.one_apply_eq, one_smul]
        rfl
  rw [h1, h1]

variable (hij : i.isLeft = j.isLeft)
  (hn : direction Λ.he Λ.u (N.handle i 0) = direction Λ'.he Λ'.u (N.handle j 0))

include hn in
/-- The directions in two handles of one kind are the same. -/
theorem direction_eq {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ ball 0 B) :
    direction Λ.he Λ.u (N.handle i p) = direction Λ'.he Λ'.u (N.handle j p) := by
  have h1 (Λ : N.RoomStart s f ε₁) (j) :
      direction Λ.he Λ.u (N.handle j p) = direction Λ.he Λ.u (N.handle j 0) := by
    obtain ⟨n₀, h⟩ := Λ.isFitting.exists_eq j
    have h2 {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ ball 0 B) :=
      h _ ((N.handle j).map_source ((N.isScaled j).source_eq ▸ hq))
    rw [h2 hp, h2 (mem_ball_self (pos_of_mem_ball hp))]
  rw [h1, h1, hn]

include hij

private theorem zeroSign_eq : zeroSign i = zeroSign j := by
  cases i <;> cases j <;> simp_all [zeroSign]

/-- The flat coordinates of two surfaces are those of the handles. -/
private theorem exists_toFun_eq (hμ : 0 < μ) {p : ℝ × ℂ}
    (hp : p ∈ (Λ.surface.still.chart i).region) : ∃ x ∈ s.roomBox,
      (Λ.surface.still.chart i).toFun p = N.handle i x ∧
        (Λ'.surface.still.chart j).toFun p = N.handle j x := by
  have h1 := Λ.hasRoom.isRayChart i
  have h2 := s.hasLongRay
  have h3 := s.nine_le_room
  obtain ⟨h4, h5⟩ := mem_of_mem_rayBox (by cases i <;> simp [zeroSign]) hμ (h1.region_eq ▸ hp)
  exact ⟨_, ⟨⟨by linarith [h4.1], by linarith [h4.2, h2.add_le, h2.lt]⟩,
    h5.le.trans (by norm_num)⟩, h1.toFun_eq p,
      zeroSign_eq hij ▸ (Λ'.hasRoom.isRayChart j).toFun_eq p⟩

include hn

/-- **Carried pairs are near the solutions on the planes**: it is enough that they are those of
another surface at one time. -/
theorem exists_isNearSlices (hμ : 0 < μ) (hB : s.right + s.room ≤ B) :
    ∀ᶠ ρ in atTop, ∀ {t₀ : ℝ} {Y ψ : M → ℍ[ℝ]}, (∀ p ∈ s.roomBox,
      Y (N.handle i p) = Λ'.A ρ t₀ (N.handle j p) ∧ ψ (N.handle i p) = Λ'.φ ρ t₀ (N.handle j p)) →
      let Z := Λ.surface.still.chart i
      ∃ g, IsNearSlices Λ.he Λ.u Z.line Z.side Z.spin Z.turn Z.region Z.toFun (1 / 2) ε₁
        (ρ ^ 2 * Z.rate) (fun t => ρ ^ 2 * Z.length t) g (fun _ => Y) fun _ => ψ := by
  have h1 := Λ.hasRoom.isRayChart i
  have h2 := Λ'.hasRoom.isRayChart j
  rw [← zeroSign_eq hij] at h2
  have h3 : (Λ'.surface.still.chart j).IsCarried (N.exchange j i (s.right + s.room))
      (Λ.surface.still.chart i) := by
    refine ⟨h2.region_eq.trans h1.region_eq.symm, h2.rate_eq.trans h1.rate_eq.symm,
      funext fun t => (h2.length_eq t).trans (h1.length_eq t).symm, ?_, fun p hp => ?_⟩
    · rw [Λ.hasRoom.spinor_eq, Λ'.hasRoom.spinor_eq, axisSpinor, axisSpinor, zeroSign_eq hij, hn]
    · obtain ⟨x, hx, h4, h5⟩ := exists_toFun_eq Λ Λ' hij hμ hp
      have h6 := s.roomBox_subset hx
      rw [h4, h5]
      exact ⟨N.mem_source_exchange.2 ⟨x, ball_subset_ball hB h6, h6, rfl⟩,
        N.exchange_handle _ (ball_subset_ball hB h6)⟩
  filter_upwards [Λ.areStarts, Λ'.areStarts] with ρ h4 h5 t₀ Y ψ h Z
  obtain ⟨g, h6⟩ := h5.2.1.exists_isNearSlices j
  refine h3.exists_isNearSlices (Λ'.isFrameIdentification Λ hμ hB j i) (fun y hy => ?_)
    (h4.2.1.exists_isNearSlices i) ⟨g, { h6 with exists_pair := fun t => h6.exists_pair t₀ }⟩
    fun t p hp => ?_
  · obtain ⟨p, hp, hp', rfl⟩ := N.mem_source_exchange.1 hy
    rw [N.exchange_handle _ hp, Λ'.direction_eq Λ hn.symm hp]
  · obtain ⟨x, hx, h7, h8⟩ := exists_toFun_eq Λ Λ' hij hμ hp
    rw [h7, h8]
    exact h x hx

variable [T2Space M] [CompactSpace M]

/-- **The pairs of two surfaces are close to each other** near the rays of two handles of one kind,
at any two times, off the places of the solutions on the planes. -/
theorem exists_norm_sub_le (hf : IsProfile (1 / 2) f) (hμ : 0 < μ) (hB : s.right + s.room ≤ B)
    (hH : s.handle.IsRaised H s.left s.right) (hA : Disjoint A (F.short.image F.short.radius)) :
    ∃ C : ℝ, ∀ᶠ ρ in atTop, ∀ t t', ∀ p ∈ s.roomBox,
      ¬(p 0 ∈ Ioo (-1 / 8) (s.start + s.room / 2 + 9 / 8) ∧ p 1 ^ 2 + p 2 ^ 2 < (1 / 10) ^ 2) →
        ‖Λ.A ρ t (N.handle i p) - Λ'.A ρ t' (N.handle j p)‖ ≤ C / ρ ∧
          ‖Λ.φ ρ t (N.handle i p) - Λ'.φ ρ t' (N.handle j p)‖ ≤ C / ρ := by
  have h1 (Λ : N.RoomStart s f ε₁) : Λ.r ≤ Λ.surface.radius := by
    linarith [Λ.four_mul_lt, Λ.surface.radius_pos]
  obtain ⟨C, hC⟩ := SolvableSurface.exists_eventually_norm_sub_le hμ hB hH hA hf Λ'.hasRoom
    Λ.hasRoom Λ'.isSection Λ.isSection Λ'.isRaySection Λ.isRaySection Λ'.ε'_pos Λ.ε'_pos (h1 Λ')
    (h1 Λ) Λ'.areStarts Λ.areStarts (by rw [zeroSign_eq hij])
    (Λ.isFrameIdentification Λ' hμ hB i j) fun p hp =>
      Λ.direction_eq Λ' hn (ball_subset_ball hB hp)
  exact ⟨C, hC.mono fun ρ h t t' => h t' t⟩

end AlignedField.RoomStart

end SeibergWitten.HeegaardPlug
