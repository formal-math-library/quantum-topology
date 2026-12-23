/-
The ends of the surface of a disc are the surfaces of its ends.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.OutsideSet
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SliceLimit
import Canon.Lemmas.SeibergWitten.VortexEnd.GivenEnds

/-!
# The ends of the surface of a disc

At both ends the surface of a holomorphic disc comes to rest. We show that its limits are the
surfaces of the constant discs there, and that the section of the surface tends to sections of them.

## Main results

* `SeibergWitten.HeegaardPlug.AlignedField.IsGuided.exists_hasSurface_end`: the limits of the
  surface.
* `SeibergWitten.HeegaardPlug.AlignedField.IsGuided.exists_handle_eq_end`: where the surface lies on
  the axes of the handles, so do its limits.
-/

open Complex Filter FloerAnalysis HeegaardFloer Manifold Metric Set SymmetricProductSpace Topology
open SeibergWitten.VortexEnd SeibergWitten.VortexLine
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S]
  [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] {g : ℕ} {o : Manifold.Orientation (𝓡 3) M}
  {ι : S → M} {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)}
  {T L w d : ℝ} {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ}
  {N : AlignedField F A H P ν ε δ μ B} {x y z : SymmetricProductSpace S g}
  {ξ ξ' : Fin g ⊕ Fin g → ℝ × ℝ → ℂ}

omit [T2Space M] [CompactSpace M] [RiemannSurface S] [Nonempty S] in
/-- The slices of the surface of a constant disc. -/
theorem AlignedField.mem_surface_const (hD : IsPlugDiagram a b c T) (hz : z ∈ torus (range ∘ a))
    {l : Fin g ⊕ Fin g → ℝ → ℂ} {s : ℝ} (h : ∀ j, ∀ t ∈ Ico 0 (N.delay j), ξ' j (s, t) = l j t)
    {p : M} : (s, p) ∈ N.surface (fun _ => z) ξ' ↔ p ∈ N.arcs (fun _ => z) l := by
  have h2 (p : S) (hp : p ∈ points z) : p ∉ c.symm '' closedBall 0 1 := fun h => by
    obtain ⟨q, hq, rfl⟩ := hz
    obtain ⟨i, rfl⟩ := mem_points_mk.1 hp
    exact disjoint_left.1 (hD.disjoint_lower i) (hq i)
      (image_mono (closedBall_subset_closedBall one_le_two) h)
  refine (N.mem_surface_iff_arcs (q := fun _ => z)
    (fun ζ _ p hp _ _ => F.height_eq_zero p (h2 p hp)) fun r _ p hp => ⟨?_, F.height_eq_zero p
      (h2 p hp)⟩).trans (or_congr (or_congr Iff.rfl (exists_congr fun j => exists_congr fun t =>
        and_congr_right fun ht => by simp only [h j t ht])) Iff.rfl)
  rintro rfl
  exact h2 _ hp (mem_image_of_mem _ (mem_closedBall_self zero_le_one))

variable {f : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)} {K κ ℓ η : ℝ}
  {G : ℝ → ExactField o} {V' : Fin g ⊕ Fin g → ℝ × ℂ × ℝ → ℂ × ℝ} (hD : IsPlugDiagram a b c T)
  (hG : N.IsGuided K κ ℓ η (fun ζ => stripForm f (ζ.re, ζ.im)) G ξ V') (hκ : 0 < κ) (hℓ : 0 < ℓ)
  (hμ : 0 < μ) (hd : 0 ≤ d) (hε : ε ∈ Ioo 0 (1 / 2)) (hB : H.radius 1 < B) (hA : IsClosed A)
  (hFA : ∀ q ∈ F.page.source, q.2 ∈ Ioo (1 + ε) (2 - ε) → F.page q ∉ A)
  (hf : IsWhitneyDisk (torus (range ∘ a)) (torus (range ∘ b)) x y f)
  (hfe : HasExponentialEnds 𝓘(ℝ, Fin g → ℂ) f x y) (ς : ℤˣ) (hς : ς = 1 ∧ z = y ∨ ς = -1 ∧ z = x)
  (hξ : ∀ j s, ∀ t ∈ Ico 0 (N.delay j),
    Tendsto (fun s => ξ j ((ς : ℤ) * s, t)) atTop (𝓝 (ξ' j (s, t))))

include hD hG hκ hℓ hμ hd hε hB hA hFA hf hfe hς hξ

/-- The arcs over an end of a disc. -/
private theorem exists_arcs : ∃ Z : Set M, N.surface (fun _ => z) ξ' = univ ×ˢ Z ∧ IsClosed Z ∧
    Disjoint Z (F.short.image F.short.radius) ∧ ∀ r > 0, ∀ O ∈ 𝓝ˢ (diagonal M), ∀ᶠ t : ℝ in atTop,
      (∀ p ∉ F.short.image r, ((ς : ℤ) * t, p) ∈ N.surface (fun ζ => stripForm f (ζ.re, ζ.im)) ξ →
        ∃ p' ∈ Z, (p, p') ∈ O) ∧
      ∀ p' ∈ Z, ∃ p, ((ς : ℤ) * t, p) ∈ N.surface (fun ζ => stripForm f (ζ.re, ζ.im)) ξ ∧
        (p, p') ∈ O := by
  have hz : z ∈ torus (range ∘ a) := by
    rcases hς with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact hf.2.1 ⟨I, by simp⟩ rfl ▸ hf.2.2.1 ⟨I, by simp⟩ (by simp) (by simp)
    · exact hf.1 ⟨-I, by simp⟩ rfl ▸ hf.2.2.1 ⟨-I, by simp⟩ (by simp) (by simp)
  obtain ⟨l, hl, h1, h2, -, -, h3⟩ := hG.exists_limit_slice (ς := (ς : ℤ)) (z := z) hD hκ hℓ hμ hd
    hε hB hA hFA hf hfe (by rcases hς with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> simp [h])
  refine ⟨_, ?_, h1, h2, h3⟩
  ext ⟨s, p⟩
  rw [N.mem_surface_const hD hz fun j t ht => tendsto_nhds_unique (hξ j s t ht) (hl j t ht)]
  simp

/-- If the surface of a disc lies in an open set on the axes of the handles, so do its limits. -/
theorem AlignedField.IsGuided.exists_handle_eq_end {W : Set M} (hW : IsOpen W) {l : ℝ} (hl : l < B)
    (h : ∀ p ∈ N.surface (fun ζ => stripForm f (ζ.re, ζ.im)) ξ, p.2 ∈ W →
      ∃ j, ∃ r ∈ Icc 0 l, N.handle j (spacePoint (r, 0)) = p.2) {p : ℝ × M}
    (hp : p ∈ N.surface (fun _ => z) ξ') (hpW : p.2 ∈ W) :
    ∃ j, ∃ r ∈ Icc 0 l, N.handle j (spacePoint (r, 0)) = p.2 := by
  obtain ⟨Z, hZ, -, -, h1⟩ := exists_arcs hD hG hκ hℓ hμ hd hε hB hA hFA hf hfe ς hς hξ
  have hQ : IsClosed (⋃ j, (fun r : ℝ => N.handle j (spacePoint (r, 0))) '' Icc 0 l) :=
    isClosed_iUnion_of_finite fun j => (isCompact_Icc.image_of_continuousOn fun r hr =>
      (N.continuousAt_axis j (by
        rw [abs_of_nonneg hr.1]
        exact hr.2.trans_lt hl)).continuousWithinAt).isClosed
  by_contra hpQ
  have hpQ' : p.2 ∉ ⋃ j, (fun r : ℝ => N.handle j (spacePoint (r, 0))) '' Icc 0 l := fun h =>
    hpQ (mem_iUnion.1 h)
  have hO : {q : M × M | q.2 ≠ p.2} ∪
      (W \ ⋃ j, (fun r : ℝ => N.handle j (spacePoint (r, 0))) '' Icc 0 l) ×ˢ univ ∈
        𝓝ˢ (diagonal M) := by
    refine IsOpen.mem_nhdsSet (((isOpen_compl_singleton (x := p.2)).preimage continuous_snd).union
      ((hW.sdiff hQ).prod isOpen_univ)) |>.2 ?_
    rintro ⟨q, q'⟩ (h2 : q = q')
    subst h2
    by_cases hq : q = p.2
    · exact .inr ⟨hq ▸ ⟨hpW, hpQ'⟩, trivial⟩
    · exact .inl hq
  obtain ⟨t, -, h2⟩ := (h1 1 one_pos _ hO).exists
  obtain ⟨q, hq, h3 | h3⟩ := h2 p.2 (hZ ▸ hp).2
  · exact h3 rfl
  · exact h3.1.2 (mem_iUnion.2 (h _ hq h3.1.1))

/-- **The limits of the surface of a disc** are the surfaces of its ends. -/
theorem AlignedField.IsGuided.exists_hasSurface_end {u : (y : M) → TangentSpace (𝓡 3) y}
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction N.isFrame u))
    (hn1 : ∀ y, direction N.isFrame u y ⬝ᵥ direction N.isFrame u y = 1)
    {St : StillSet N.isFrame u (Fin g ⊕ Fin g)} {v : ℝ → M → Fin 3 → ℝ} {h : ℝ → M → ℝ} {V : Set M}
    (hfill : ∀ t, (G t).IsFilled V (v t) (h t)) {G' : ExactField o}
    (hG' : ∀ y, Tendsto (fun t => (G ((ς : ℤ) * t)).field y) atTop (𝓝 (G'.field y)))
    {hFN : ∀ y ∈ F.short.image F.short.radius, ∀ k, N.frame k y = F.frame k y} {ρ : ℝ} {hρ : 0 < ρ}
    {hρF : ρ ≤ F.short.radius} {k m : Unit → ℕ} {r : Unit → ℝ}
    {α : (i : Unit) → Fin (k i) → ℂ → ℂ} {α' : (i : Unit) → Fin (m i) → ℂ → ℂ} {σ : ℝ → M → ℍ[ℝ]}
    (hS : St.HasSurface v h (fun _ => (F.short.congr hFN).shrink hρ hρF) k k m r V
      (N.surface (fun ζ => stripForm f (ζ.re, ζ.im)) ξ) α α' σ) {v' : M → Fin 3 → ℝ} {σ' : M → ℍ[ℝ]}
    (hv : ∀ y, Tendsto (fun t => v ((ς : ℤ) * t) y) atTop (𝓝 (v' y)))
    (hσ : ∀ y, Tendsto (fun t => σ ((ς : ℤ) * t) y) atTop (𝓝 (σ' y))) :
    ∃ h' : M → ℝ, G'.IsFilled V v' h' ∧ let k' := if ς = 1 then m else k
      St.HasSurface (fun _ => v') (fun _ => h') (fun _ => (F.short.congr hFN).shrink hρ hρF) k' k'
        k' r V (N.surface (fun _ => z) ξ') (fun _ _ _ => 0) (fun _ _ _ => 0) fun _ => σ' := by
  obtain ⟨Z, hZ, hZ1, hZ2, h1⟩ := exists_arcs hD hG hκ hℓ hμ hd hε hB hA hFA hf hfe ς hς hξ
  obtain ⟨h', hh', hh⟩ := hS.isSteady_length.exists_tendsto (he := N.isFrame) ς
  rw [hZ]
  have h2 := hS.limit_of_slices hn hn1 ς hZ1
    (fun _ => hZ2.mono_right (image_mono fun p hp => lt_of_lt_of_le hp hρF)) (fun O hO => by
      filter_upwards [h1 (ρ / 2) (half_pos hρ) O hO] with t ht
      exact ⟨fun y _ hy => ht.1 y (hy ()), fun y' hy' => ht.2 y' hy'.1⟩) hv hh hσ
  obtain ⟨c, hc, hc'⟩ := h2.exists_pos
  exact ⟨h', ⟨hS.isClosed, h2.isSteady_field.contMDiff.comp (f := fun y : M => ((0 : ℝ), y))
    (contMDiff_const.prodMk contMDiff_id), hh', h2.dotProduct_self 0,
    fun y => hc.trans_le (hc' 0 y), fun y hy => tendsto_nhds_unique (hG' y)
      (((hh y).smul (hv y)).congr fun t => ((hfill _).field_eq y hy).symm)⟩, h2⟩

end SeibergWitten.HeegaardPlug
