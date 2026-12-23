import Canon.Other.Proofs.Lemmas.Manifold.PL.ComplexMotion
import Canon.Other.Proofs.Lemmas.Manifold.PL.Displace
import Canon.Other.Proofs.Lemmas.Manifold.PL.ImageComplex
import Canon.Other.Proofs.Lemmas.Manifold.PL.TransversalFaces

/-!
# Moving a complex into general position by a homeomorphism of space

The vertices of a finite complex outside a given set are moved by arbitrarily little, so that a
piecewise affine homeomorphism of space carries the complex along and every moved face crosses a
second complex transversally.

## Main results

* `Canon.eventually_exists_homeomorph_id`, `Canon.eventually_complexCarries_id`: nearby positions
  of the vertices are carried, by a homeomorphism near the identity if wanted.
* `Canon.exists_imageComplex_of_complexCarries`: the carried complex.
* `Canon.exists_genericMotion`: the general position.
-/

open Set Filter Module
open scoped Topology NNReal

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K K₂ : Geometry.SimplicialComplex ℝ E}

/-- Every displacement of the vertices of a finite complex by little enough is induced by a
piecewise affine homeomorphism of space that differs from the identity by a map with as small a
Lipschitz constant as wanted. -/
theorem eventually_exists_homeomorph_id [FiniteDimensional ℝ E] (hK : K.faces.Finite) {ε : ℝ≥0}
    (hε : 0 < ε) :
    ∀ᶠ q in 𝓝 (id : E → E), ∃ G : E ≃ₜ E, IsPiecewiseAffineOn G univ ∧
      IsPiecewiseAffineOn G.symm univ ∧ (∃ R : ℝ, ∀ x, R < ‖x‖ → G x = x) ∧
      LipschitzWith ε (fun x => G x - x) ∧
      ∀ s ∈ hK.toFinset, ∀ w : E → ℝ, (∀ v ∈ s, 0 ≤ w v) → ∑ v ∈ s, w v = 1 →
        G (∑ v ∈ s, w v • v) = ∑ v ∈ s, w v • q v := by
  classical
  let V₀ : Finset E := hK.toFinset.biUnion id
  have hV : ∀ {s}, s ∈ K.faces → ∀ v ∈ s, v ∈ V₀ := fun {s} hs v hv =>
    Finset.mem_biUnion.2 ⟨s, hK.mem_toFinset.2 hs, hv⟩
  let Γ : Finset (Finset V₀) := hK.toFinset.image fun s => s.subtype (· ∈ V₀)
  have hcoe : ∀ {s}, s ∈ K.faces →
      ((↑) : V₀ → E) '' (s.subtype (· ∈ V₀) : Finset V₀) = (s : Set E) := fun {s} hs => by
    ext x
    refine ⟨?_, fun hx => ⟨⟨x, hV hs x hx⟩, by simpa using hx, rfl⟩⟩
    rintro ⟨v, hv, rfl⟩
    simpa using hv
  have hΓ : IsStraightComplex Γ ((↑) : V₀ → E) := by
    refine ⟨Subtype.val_injective, fun σ hσ => ?_, fun σ hσ τ hτ _ => ?_⟩
    · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hσ
      let e : (s.subtype (· ∈ V₀) : Finset V₀) ↪ s :=
        ⟨fun v => ⟨v.1.1, Finset.mem_subtype.1 v.2⟩, fun v w h => by
          exact Subtype.ext (Subtype.ext (Subtype.mk.inj h))⟩
      exact (K.indep (hK.mem_toFinset.1 hs)).comp_embedding e
    · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hσ
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hτ
      rw [hK.mem_toFinset] at hs ht
      rw [hcoe hs, hcoe ht, image_inter Subtype.val_injective, hcoe hs, hcoe ht]
      exact K.inter_subset_convexHull hs ht
  have hres : Tendsto (fun (q : E → E) (v : V₀) => q v) (𝓝 id) (𝓝 ((↑) : V₀ → E)) :=
    Continuous.tendsto' (f := fun (q : E → E) (v : V₀) => q v)
      (continuous_pi fun v => continuous_apply (v : E)) _ _ rfl
  filter_upwards [hres.eventually (hΓ.eventually_exists_homeomorph hε)] with q hq
  obtain ⟨G, hG, hG', hR, hL, hΓq⟩ := hq
  refine ⟨G, hG, hG', hR, hL, fun s hs w hw hw1 => ?_⟩
  have hmem : ∀ v ∈ s, v ∈ V₀ := hV (hK.mem_toFinset.1 hs)
  have h := hΓq _ (Finset.mem_image_of_mem _ hs) (fun v => w v)
    (fun v hv => hw _ (Finset.mem_subtype.1 hv))
    (by rw [Finset.sum_subtype_of_mem w hmem]; exact hw1)
  rw [Finset.sum_subtype_of_mem (fun v => w v • v) hmem,
    Finset.sum_subtype_of_mem (fun v => w v • q v) hmem] at h
  exact h

/-- Every displacement of the vertices of a finite complex by little enough is carried by space. -/
theorem eventually_complexCarries_id [FiniteDimensional ℝ E] (hK : K.faces.Finite) :
    ∀ᶠ q in 𝓝 (id : E → E), ComplexCarries hK.toFinset id q :=
  (eventually_exists_homeomorph_id hK one_pos).mono fun _ ⟨G, h₁, h₂, h₃, _, h₅⟩ =>
    ⟨G, h₁, h₂, h₃, h₅⟩

/-- A map that acts on the weights of a simplex as a map of its vertices does is affine there. -/
theorem exists_affine_eqOn_of_weights [FiniteDimensional ℝ E] {f q : E → E} {s : Finset E}
    (hs : AffineIndependent ℝ ((↑) : s → E)) (h : ∀ w : E → ℝ, (∀ v ∈ s, 0 ≤ w v) →
      ∑ v ∈ s, w v = 1 → f (∑ v ∈ s, w v • v) = ∑ v ∈ s, w v • q v) :
    ∃ g : E →ᴬ[ℝ] E, EqOn f g (convexHull ℝ (s : Set E)) := by
  obtain ⟨g, hg⟩ := exists_affine_interpolation hs q
  refine ⟨g, fun x hx => ?_⟩
  obtain ⟨w, hw, hw1, rfl⟩ := Finset.mem_convexHull'.1 hx
  rw [h w hw hw1, affine_map_finsetSum g s hw1 fun v => v]
  exact Finset.sum_congr rfl fun v hv => by rw [hg v hv]

/-- The complex carried by a piecewise affine homeomorphism that is given at its vertices: each
face goes onto the hull of the images of its vertices, and a face with all vertices fixed stays
pointwise. -/
theorem exists_imageComplex_of_complexCarries [FiniteDimensional ℝ E] [DecidableEq E]
    (hK : K.faces.Finite) {q : E → E}
    (h : ComplexCarries hK.toFinset id q) :
    ∃ (G : E ≃ₜ E) (K' : Geometry.SimplicialComplex ℝ E),
      IsPiecewiseAffineOn G univ ∧ IsPiecewiseAffineOn G.symm univ ∧
      (∃ R : ℝ, ∀ x, R < ‖x‖ → G x = x) ∧
      (∀ s ∈ K.faces, G '' convexHull ℝ (s : Set E) = convexHull ℝ (q '' s)) ∧
      (∀ s ∈ K.faces, (∀ v ∈ s, q v = v) → EqOn G id (convexHull ℝ (s : Set E))) ∧
      InjOn q K.vertices ∧ K'.faces = Finset.image q '' K.faces ∧ K'.faces.Finite ∧
      K'.space = G '' K.space := by
  obtain ⟨G, hG, hG', hR, hq⟩ := h
  have hval : ∀ s ∈ K.faces, ∀ w : E → ℝ, (∀ v ∈ s, 0 ≤ w v) → ∑ v ∈ s, w v = 1 →
      G (∑ v ∈ s, w v • v) = ∑ v ∈ s, w v • q v := fun s hs w hw hw1 => by
    simpa using hq s (hK.mem_toFinset.2 hs) w hw hw1
  have hvert : ∀ v ∈ K.vertices, G v = q v := fun v hv => by
    simpa using hval {v} hv (fun _ => 1) (by simp) (by simp)
  have himg : ∀ s ∈ K.faces, G '' convexHull ℝ (s : Set E) = convexHull ℝ (q '' s) := by
    intro s hs
    apply Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨w, hw, hw1, rfl⟩ := Finset.mem_convexHull'.1 hx
      rw [hval s hs w hw hw1]
      exact sum_smul_mem_convexHull_image hw hw1
    · intro y hy
      obtain ⟨w, hw, hw1, rfl⟩ := exists_weights_of_mem_convexHull_image hy
      exact ⟨_, Finset.mem_convexHull'.2 ⟨w, hw, hw1, rfl⟩, hval s hs w hw hw1⟩
  have haff : ∀ s ∈ K.faces, ∃ g : E →ᴬ[ℝ] E, EqOn G g (convexHull ℝ (s : Set E)) := fun s hs =>
    exists_affine_eqOn_of_weights (K.indep hs) (hval s hs)
  obtain ⟨K', hfaces, hfin, hspace⟩ := exists_imageComplex hK haff
    (fun s _ => G.injective.injOn) fun s _ t ht x _ y hy hxy =>
      ⟨t, ht, rfl, G.injective hxy ▸ hy⟩
  refine ⟨G, K', hG, hG', hR, himg, fun s hs hfix x hx => ?_, fun v hv v' hv' he => ?_, ?_, hfin,
    hspace⟩
  · obtain ⟨w, hw, hw1, rfl⟩ := Finset.mem_convexHull'.1 hx
    rw [hval s hs w hw hw1]
    exact Finset.sum_congr rfl fun v hv => by rw [hfix v hv]
  · rw [← hvert v hv, ← hvert v' hv'] at he
    exact G.injective he
  · rw [hfaces]
    refine image_congr fun s hs => Finset.image_congr fun v hv => hvert v ?_
    exact K.down_closed hs (Finset.singleton_subset_iff.2 hv) (Finset.singleton_nonempty v)

/-- The zeros of an affine function which is somewhere not zero are spanned by few points. -/
theorem exists_finset_affineSpan_zeros [FiniteDimensional ℝ E] (l : E →ᴬ[ℝ] ℝ)
    (hl : ∃ x, l x ≠ 0) :
    ∃ b : Finset E, b.card ≤ finrank ℝ E ∧ ∀ x, l x = 0 → x ∈ affineSpan ℝ (b : Set E) := by
  obtain ⟨b, hb, hspan, hind⟩ := exists_affineIndependent ℝ E {x | l x = 0}
  have := (finite_set_of_fin_dim_affineIndependent ℝ hind).fintype
  refine ⟨b.toFinset, ?_, fun x hx => ?_⟩
  · have hle := hind.card_le_finrank_succ
    rw [Subtype.range_coe] at hle
    rcases Nat.lt_or_ge b.toFinset.card (finrank ℝ E + 1) with h | h
    · omega
    · have h2 := Submodule.finrank_le (vectorSpan ℝ b)
      have htop : affineSpan ℝ b = ⊤ := by
        have := hind.affineSpan_eq_top_iff_card_eq_finrank_add_one.2
          (by
            have : Nat.card ↥b = Nat.card {x // x ∈ b} := rfl
            simp only [Set.toFinset_card, Fintype.card_eq_nat_card] at h hle ⊢
            omega)
        rwa [Subtype.range_coe] at this
      obtain ⟨x, hx⟩ := hl
      refine absurd ?_ hx
      have hmem : x ∈ (affineSpan ℝ ({0} : Set ℝ)).comap (l : E →ᵃ[ℝ] ℝ) :=
        affineSpan_le.2 (fun y hy => by simpa using hy)
          (hspan ▸ htop ▸ AffineSubspace.mem_top ℝ E x)
      simpa using hmem
  · rw [Set.coe_toFinset, hspan]
    exact mem_affineSpan ℝ hx

/-- **General position by a motion of space.** The vertices of a finite complex outside `Q` move,
as little as a given condition requires, to positions to which space carries the complex, so that
a moved face whose interior meets a face of a second complex has enough vertices with it and,
enlarged or not, spans space with it; and no moved vertex is a zero of the given affine
functions. -/
theorem exists_genericMotion [FiniteDimensional ℝ E] [DecidableEq E] (hK : K.faces.Finite)
    (hK₂ : K₂.faces.Finite) (hdim : 0 < finrank ℝ E) (Q : Set E)
    (Φ : Finset (E →ᴬ[ℝ] ℝ)) (hΦ : ∀ l ∈ Φ, ∃ x, l x ≠ 0) {C : (E → E) → Prop}
    (hC : ∀ᶠ q in 𝓝 (id : E → E), C q) :
    ∃ q : E → E, C q ∧ (∀ v ∈ Q, q v = v) ∧ ComplexCarries hK.toFinset id q ∧
      (∀ v ∈ K.vertices, v ∉ Q → ∀ l ∈ Φ, l (q v) ≠ 0) ∧
      ∀ s ∈ K.faces, ¬ (s : Set E) ⊆ Q → ∀ t ∈ K₂.faces,
        (openFace (s.image q) ∩ openFace t).Nonempty →
          finrank ℝ E + 2 ≤ (s.image q).card + t.card ∧
          ∀ a b : Finset E, s.image q ⊆ a → t ⊆ b → affineSpan ℝ (↑(a ∪ b) : Set E) = ⊤ := by
  classical
  let V₀ : Finset E := hK.toFinset.biUnion id
  choose! z hzc hzs using fun l (hl : l ∈ Φ) => exists_finset_affineSpan_zeros l (hΦ l hl)
  let W₀ : Finset E := hK₂.toFinset.biUnion id ∪ Φ.biUnion z
  let M : Finset (E ⊕ E) := (V₀.filter (· ∉ Q)).map ⟨Sum.inl, Sum.inl_injective⟩
  let P : Finset (E ⊕ E) := V₀.disjSum W₀
  have hM : M ⊆ P := fun x hx => by
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.1 hx
    exact Finset.inl_mem_disjSum.2 (Finset.mem_filter.1 hv).1
  choose g hfix hclose hgen using fun k : ℕ => exists_generalPosition (Sum.elim id id) P M hM hdim
    (Nat.one_div_pos_of_nat (α := ℝ) (n := k))
  let r : ℕ → E → E := fun k v => g k (.inl v)
  have htend : Tendsto r atTop (𝓝 id) := tendsto_pi_nhds.2 fun v => tendsto_iff_dist_tendsto_zero.2
    (squeeze_zero (fun _ => dist_nonneg) (fun k => (hclose k (.inl v)).le)
      tendsto_one_div_add_atTop_nhds_zero_nat)
  obtain ⟨k, hCk, hcarry⟩ :=
    (htend.eventually (hC.and (eventually_complexCarries_id hK))).exists
  have hg₂ : ∀ u, g k (.inr u) = u := fun u => hfix k _ fun h => by
    obtain ⟨v', -, he⟩ := Finset.mem_map.1 h
    simp at he
  refine ⟨r k, hCk, fun v hv => hfix k _ fun h => ?_, hcarry, fun v hv hvQ l hl h0 => ?_,
    fun s hs hsQ t ht hne => ?_⟩
  · obtain ⟨v', hv', he⟩ := Finset.mem_map.1 h
    cases Sum.inl_injective he
    exact (Finset.mem_filter.1 hv').2 hv
  · have hvV : v ∈ V₀ := Finset.mem_biUnion.2 ⟨{v}, hK.mem_toFinset.2 hv, by simp⟩
    refine hgen k (.inl v) (Finset.mem_map.2 ⟨v, Finset.mem_filter.2 ⟨hvV, hvQ⟩, rfl⟩)
      ((z l).map ⟨Sum.inr, Sum.inr_injective⟩) (fun x hx => ?_) (by simp)
      (by rw [Finset.card_map]; exact hzc l hl) ?_
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_map.1 hx
      exact Finset.inr_mem_disjSum.2
        (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨l, hl, hu⟩))
    · rw [Finset.coe_map, image_image]
      simpa [hg₂] using hzs l hl _ h0
  obtain ⟨v, hvs, hvQ⟩ := not_subset.1 hsQ
  have hvV : v ∈ V₀ := Finset.mem_biUnion.2 ⟨s, hK.mem_toFinset.2 hs, hvs⟩
  have hvM : Sum.inl v ∈ M :=
    Finset.mem_map.2 ⟨v, Finset.mem_filter.2 ⟨hvV, hvQ⟩, rfl⟩
  -- general position among the moved points
  have hgp : ∀ A ⊆ P.image (g k), r k v ∉ A → A.card ≤ finrank ℝ E →
      r k v ∉ affineSpan ℝ (A : Set E) := by
    intro A hA hvA hcard
    obtain ⟨A', hA', hAi, hinj⟩ := Finset.exists_subset_injOn_image_eq_of_surjOn (f := g k)
      (P : Set (E ⊕ E)) A fun a ha => by
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 (hA ha)
        exact ⟨x, hx, rfl⟩
    have := hgen k _ hvM A' (fun x hx => hA' hx)
      (fun h => hvA (hinj ▸ Finset.mem_image_of_mem _ h))
      (by rw [← Finset.card_image_of_injOn hAi, hinj]; exact hcard)
    rwa [← Finset.coe_image, hinj] at this
  have hsP : s.image (r k) ⊆ P.image (g k) := fun x hx => by
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hx
    exact Finset.mem_image_of_mem _ (Finset.inl_mem_disjSum.2
      (Finset.mem_biUnion.2 ⟨s, hK.mem_toFinset.2 hs, hu⟩))
  have htP : t ⊆ P.image (g k) := fun u hu => Finset.mem_image.2 ⟨.inr u,
    Finset.inr_mem_disjSum.2 (Finset.mem_union_left _
      (Finset.mem_biUnion.2 ⟨t, hK₂.mem_toFinset.2 ht, hu⟩)), hg₂ u⟩
  have hvt : r k v ∉ t := fun h => by
    have hu : (Sum.inr (r k v) : E ⊕ E) ∈ P := Finset.inr_mem_disjSum.2 (Finset.mem_union_left _
      (Finset.mem_biUnion.2 ⟨t, hK₂.mem_toFinset.2 ht, h⟩))
    refine hgen k _ hvM {.inr (r k v)} (Finset.singleton_subset_iff.2 hu) (by simp)
      (by rw [Finset.card_singleton]; exact hdim) ?_
    rw [Finset.coe_singleton, image_singleton, AffineSubspace.mem_affineSpan_singleton, hg₂]
  obtain ⟨x, hxs, hxt⟩ := hne
  have htop := affineSpan_erase_union_eq_top hgp hsP htP (Finset.mem_image_of_mem _ hvs) hvt hxs hxt
  refine ⟨?_, fun a b ha hb => top_unique (htop.ge.trans (affineSpan_mono ℝ (Finset.coe_subset.2
    (Finset.union_subset_union ((Finset.erase_subset _ _).trans ha) hb))))⟩
  have := finrank_lt_card_of_affineSpan_eq_top htop
  have := Finset.card_union_le ((s.image (r k)).erase (r k v)) t
  have := Finset.card_erase_add_one (Finset.mem_image_of_mem (r k) hvs)
  omega

end Canon
