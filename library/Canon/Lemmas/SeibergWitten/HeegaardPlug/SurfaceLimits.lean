/-
The limits of rigid surfaces at their ends.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.DiscEnds
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ExistsGuided
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RigidLines
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SliceLimit
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StaticStrip

/-!
# The limits of rigid surfaces

A rigid surface of the plug rests at its ends. We show that its limits are the data of a surface
that does not move: the constant lines through the generator at the end, the limits of the unit
field and of the normal section, and a length for which the field at the end is filled.

## Main result

* `SeibergWitten.HeegaardPlug.AlignedField.RigidSurface.exists_hasSurface_end`.
-/

open Complex Filter FloerAnalysis HeegaardFloer Metric Set Topology
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M]
  [BorelSpace M] [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ} {N : AlignedField F A H P ν ε δ μ B}
  {K κ ℓ η δ₁ η₁ δ₀ : ℝ} {C : ℕ → ℝ} {u : (y : M) → TangentSpace (𝓡 3) y} {G₁ G₂ G : ExactField o}
  {x y z : SymmetricProductSpace S g} {k m n j : ℕ} {σ₀ : Option ℂ}
  {f : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)} {ς : ℤˣ} {z' : Fin g ⊕ Fin g → ℝ}

/-- **The limits of a rigid surface** are the surfaces of its ends, with constant lines. -/
theorem AlignedField.RigidSurface.exists_hasSurface_end
    (R : N.RigidSurface K κ ℓ C η (fun ζ => stripForm f (ζ.re, ζ.im)) u G₁ G₂ x k m n δ₁ η₁ σ₀)
    (hD : IsPlugDiagram a b c T) (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction N.isFrame u))
    (hn1 : ∀ y, direction N.isFrame u y ⬝ᵥ direction N.isFrame u y = 1) (hκ : 0 < κ) (hℓ : 0 < ℓ)
    (hμ : 0 < μ) (hμℓ : μ < 2 * ℓ) (hd : 0 ≤ d) (hδ : 0 < δ) (hδ₀ : 0 < δ₀)
    (hν : ∀ j, IsSqueeze w δ₀ (P j) (ν j)) (hε : ε ∈ Ioo 0 (1 / 2)) (hB : H.radius 1 < B)
    (hA : IsClosed A) (hFA : ∀ q ∈ F.page.source, q.2 ∈ Ioo (1 + ε) (2 - ε) → F.page q ∉ A)
    (hf : IsWhitneyDisk (torus (range ∘ a)) (torus (range ∘ b)) x y f)
    (hfe : HasExponentialEnds 𝓘(ℝ, Fin g → ℂ) f x y)
    (hς : ς = 1 ∧ G = G₂ ∧ z = y ∧ j = m ∨ ς = -1 ∧ G = G₁ ∧ z = x ∧ j = k)
    (hz' : ∀ j, Tendsto (fun s : ℝ => R.edge j ((ς : ℤ) * s, 0)) atTop (𝓝 (z' j : ℂ)))
    {v' : M → Fin 3 → ℝ} {σ' : M → ℍ[ℝ]}
    (hv : ∀ y, Tendsto (fun t => R.unit ((ς : ℤ) * t) y) atTop (𝓝 (v' y)))
    (hσ : ∀ y, Tendsto (fun t => R.σ ((ς : ℤ) * t) y) atTop (𝓝 (σ' y))) :
    let ξ' (j : Fin g ⊕ Fin g) := (N.guide j fun _ => z' j).curve
    N.IsStill η z' G ∧ (∀ j s, ∀ t ∈ Ico 0 (N.delay j),
      Tendsto (fun s' : ℝ => R.curve j ((ς : ℤ) * s', t)) atTop (𝓝 (ξ' j (s, t)))) ∧
    ∃ (Z : Set M) (h' : M → ℝ), IsClosed Z ∧ Disjoint Z (F.short.image F.short.radius) ∧
      N.surface (fun _ => z) ξ' = univ ×ˢ Z ∧
      (∀ y, Tendsto (fun t => R.length ((ς : ℤ) * t) y) atTop (𝓝 (h' y))) ∧
      G.IsFilled R.ends v' h' ∧
      R.still.HasSurface (fun _ => v') (fun _ => h') (fun _ : Unit => R.tube) (fun _ => j)
        (fun _ => j) (fun _ => j) (fun _ => F.short.rotation 0) R.ends
        (univ ×ˢ Z) (fun _ _ _ => 0) (fun _ _ _ => 0) fun _ => σ' := by
  intro ξ'
  -- the direction of the time
  obtain ⟨l, hl, i, hi, hlim⟩ : ∃ l : Filter ℝ, (l = atBot ∨ l = atTop) ∧ ∃ i : Fin 2,
      (![G₁, G₂] i = G ∧ ![(atBot : Filter ℝ), atTop] i = l) ∧
        Tendsto (fun s : ℝ => ((ς : ℤ) : ℝ) * s) atTop l := by
    rcases hς with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩
    · exact ⟨atTop, .inr rfl, 1, ⟨rfl, rfl⟩, tendsto_id.congr fun s => by simp⟩
    · exact ⟨atBot, .inl rfl, 0, ⟨rfl, rfl⟩, by simpa using tendsto_neg_atTop_atBot⟩
  obtain ⟨x', hx'⟩ := R.exists_isStill
  have hedge := (hx' i).2
  rw [hi.2] at hedge
  have hxz : x' i = z' := funext fun j => Complex.ofReal_injective <|
    tendsto_nhds_unique ((hedge j).comp hlim) (hz' j)
  rw [hxz] at hedge
  have hξ (j s) (t : ℝ) (ht : t ∈ Ico 0 (N.delay j)) :
      Tendsto (fun s' : ℝ => R.curve j ((ς : ℤ) * s', t)) atTop (𝓝 (ξ' j (s, t))) := by
    simp only [ξ', N.curve_guide_const_eq j _ s, R.curve_eq]
    exact (N.tendsto_guide hμ hμℓ hκ hδ hδ₀ (hν j) (R.isEdge j) hl (hedge j) ht).comp hlim
  refine ⟨hi.1 ▸ hxz ▸ (hx' i).1, hξ, ?_⟩
  -- the slices
  have hz : z ∈ torus (range ∘ a) := by
    rcases hς with ⟨-, -, rfl, -⟩ | ⟨-, -, rfl, -⟩
    · exact hf.2.1 ⟨I, by simp⟩ rfl ▸ hf.2.2.1 ⟨I, by simp⟩ (by simp) (by simp)
    · exact hf.1 ⟨-I, by simp⟩ rfl ▸ hf.2.2.1 ⟨-I, by simp⟩ (by simp) (by simp)
  obtain ⟨Λ, hΛ, hZ, hZF, -, -, hZX⟩ := R.isGuided.exists_limit_slice (ς := (ς : ℤ)) (z := z) hD hκ
    hℓ hμ hd hε hB hA hFA hf hfe (by
      rcases hς with ⟨rfl, -, h, -⟩ | ⟨rfl, -, h, -⟩ <;> simp [h])
  have hsurf : N.surface (fun _ => z) ξ' = univ ×ˢ N.arcs (fun _ => z) Λ := by
    ext ⟨s, p⟩
    exact (N.mem_surface_const hD hz (l := Λ) fun j t ht =>
      tendsto_nhds_unique (hξ j s t ht) (hΛ j t ht)).trans (by simp)
  -- the page is gone
  obtain ⟨t₀, ht₀⟩ := N.exists_mem_surfaceWith_iff (by linarith [hD.lt])
    (fun ζ => stripForm f (ζ.re, ζ.im)) R.curve σ₀ (half_pos R.radius_pos)
      (by linarith [R.radius_le, R.radius_pos])
  obtain ⟨h', hh', hh⟩ := R.hasSurface.isSteady_length.exists_tendsto (he := N.isFrame) ς
  have h := R.hasSurface.limit_of_slices hn hn1 ς hZ
    (fun _ => hZF.mono_right (image_mono fun p hp => lt_of_lt_of_le hp R.radius_le)) (fun O hO => by
      filter_upwards [hZX (R.radius / 2) (half_pos R.radius_pos) O hO, eventually_gt_atTop t₀]
        with t ht htt
      refine ⟨fun y _ hy h => ht.1 y (hy ()) ((ht₀ (ς * t, y) ?_ (hy ())).1 h), fun y' hy' => ?_⟩
      · refine htt.trans_le ((le_abs_self t).trans_eq ?_)
        obtain rfl | rfl := Int.units_eq_one_or ς <;> simp
      · obtain ⟨y, hy, hyO⟩ := ht.2 y' hy'.1
        exact ⟨y, N.surface_subset_surfaceWith hy, hyO⟩) hv hh hσ
  rw [show (if ς = 1 then fun _ : Unit => m else fun _ => k) = fun _ => j by
    rcases hς with ⟨rfl, -, -, rfl⟩ | ⟨rfl, -, -, rfl⟩ <;> simp] at h
  obtain ⟨c, hc, hc'⟩ := h.exists_pos
  have hfield (y : M) : Tendsto (fun t => (R.field (ς * t)).field y) atTop (𝓝 (G.field y)) := by
    rcases hς with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩
    · simpa using (R.isMovingField.isSteady.2 y).2
    · simpa [Function.comp_def] using
        ((R.isMovingField.isSteady.2 y).1).comp tendsto_neg_atTop_atBot
  refine ⟨_, h', hZ, hZF, hsurf, hh, ⟨R.hasSurface.isClosed, ?_, hh', h.dotProduct_self 0,
    fun y => hc.trans_le (hc' 0 y), fun y hy => tendsto_nhds_unique (hfield y)
      (((hh y).smul (hv y)).congr fun t => ((R.isFilled _).field_eq y hy).symm)⟩, h⟩
  exact h.isSteady_field.contMDiff.comp (f := fun y : M => ((0 : ℝ), y))
    (contMDiff_const.prodMk contMDiff_id)

end SeibergWitten.HeegaardPlug
