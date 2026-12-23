/-
The glued space of a finite gluing is compact and Hausdorff.
-/
import Canon.Lemmas.Topology.TetrahedralGluing.Iso
import Canon.Lemmas.Topology.CompactQuotient

/-!
# Glued spaces of finite gluings

The identifications of a finite gluing are finitely many affine maps between faces, so the
relation that they generate is closed and the glued space is compact and Hausdorff.
-/

open Equiv Set

namespace TetrahedralGluing

universe u

variable {τ : Type u} (G : TetrahedralGluing τ)

/-- The coordinate permutation `e` carries each point of `s` that vanishes on `Z` to a point of
`t` with the same image. -/
def IsLinkedBy (s t : τ) (e : Perm (Fin 4)) (Z : Finset (Fin 4)) : Prop :=
  ∀ x : stdSimplex ℝ (Fin 4), (∀ z ∈ Z, x z = 0) →
    Quot.mk G.Glued ⟨s, x⟩ = Quot.mk G.Glued ⟨t, relabelPoint e⁻¹ x⟩

/-- Points with one image correspond by such a permutation. -/
theorem exists_isLinkedBy {p q : Σ _ : τ, stdSimplex ℝ (Fin 4)}
    (h : Quot.mk G.Glued p = Quot.mk G.Glued q) : ∃ e Z, G.IsLinkedBy p.1 q.1 e Z ∧
      (∀ z ∈ Z, p.2 z = 0) ∧ q.2 = relabelPoint e⁻¹ p.2 := by
  induction Quot.eqvGen_exact h with
  | rel p q hpq =>
    obtain ⟨a, ha, hq, hc⟩ := hpq
    refine ⟨G.vertexMap (p.1, a), {a}, fun x hx => Quot.sound ⟨a, hx a (by simp), hq,
      fun c => by simp⟩, by simp [ha], ?_⟩
    ext c
    simpa using hc ((G.vertexMap (p.1, a))⁻¹ c)
  | refl p => exact ⟨1, ∅, fun x _ => by congr 2, by simp, by ext c; simp⟩
  | symm p q _ ih =>
    obtain ⟨e, Z, hl, hp, he⟩ := ih (Quot.eqvGen_sound ‹_›)
    refine ⟨e⁻¹, Z.image e, fun x hx => ?_, ?_, ?_⟩
    · have := hl (relabelPoint e x) fun z hz => by simpa using hx (e z) (Finset.mem_image_of_mem e hz)
      rw [inv_inv]
      refine (Eq.trans this ?_).symm
      congr 2
      ext c
      simp
    · rintro _ hz
      obtain ⟨z, hz', rfl⟩ := Finset.mem_image.1 hz
      simpa [he] using hp z hz'
    · ext c
      simp [he]
  | trans p q r _ _ ih ih' =>
    obtain ⟨e, Z, hl, hp, he⟩ := ih (Quot.eqvGen_sound ‹_›)
    obtain ⟨e', Z', hl', hq, he'⟩ := ih' (Quot.eqvGen_sound ‹_›)
    refine ⟨e' * e, Z ∪ Z'.image e.symm, fun x hx => ?_, ?_, ?_⟩
    · refine (hl x fun z hz => hx z (Finset.mem_union_left _ hz)).trans
        ((hl' _ fun z hz => ?_).trans ?_)
      · simpa [Perm.inv_def] using
          hx (e.symm z) (Finset.mem_union_right _ (Finset.mem_image_of_mem e.symm hz))
      · congr 2
    · intro z hz
      rcases Finset.mem_union.1 hz with hz | hz
      · exact hp z hz
      · obtain ⟨z', hz', rfl⟩ := Finset.mem_image.1 hz
        simpa [he, Perm.inv_def] using hq z' hz'
    · rw [he', he]
      rfl

variable [Finite τ]

/-- The pairs of points with one image form a closed set. -/
theorem isClosed_setOf_mk_eq :
    IsClosed {pq : (Σ _ : τ, stdSimplex ℝ (Fin 4)) × (Σ _ : τ, stdSimplex ℝ (Fin 4)) |
      Quot.mk G.Glued pq.1 = Quot.mk G.Glued pq.2} := by
  let I := {d : τ × τ × Perm (Fin 4) × Finset (Fin 4) // G.IsLinkedBy d.1 d.2.1 d.2.2.1 d.2.2.2}
  let g : I → stdSimplex ℝ (Fin 4) →
      (Σ _ : τ, stdSimplex ℝ (Fin 4)) × (Σ _ : τ, stdSimplex ℝ (Fin 4)) :=
    fun d x => (⟨d.1.1, x⟩, ⟨d.1.2.1, relabelPoint d.1.2.2.1⁻¹ x⟩)
  have hg : ∀ d, Continuous (g d) := fun d =>
    Continuous.prodMk (continuous_sigmaMk (σ := fun _ : τ => stdSimplex ℝ (Fin 4)))
      ((continuous_sigmaMk (σ := fun _ : τ => stdSimplex ℝ (Fin 4))).comp
        (continuous_relabelPoint _))
  have heq : {pq : (Σ _ : τ, stdSimplex ℝ (Fin 4)) × (Σ _ : τ, stdSimplex ℝ (Fin 4)) |
      Quot.mk G.Glued pq.1 = Quot.mk G.Glued pq.2} =
      ⋃ d : I, g d '' {x | ∀ z ∈ d.1.2.2.2, x z = 0} := by
    ext ⟨p, q⟩
    simp only [mem_ofPred_eq, mem_iUnion, mem_image]
    constructor
    · intro h
      obtain ⟨e, Z, hl, hp, he⟩ := G.exists_isLinkedBy h
      exact ⟨⟨(p.1, q.1, e, Z), hl⟩, p.2, hp, Prod.ext rfl (Sigma.ext rfl (heq_of_eq he.symm))⟩
    · rintro ⟨d, x, hx, hd⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ hd
      exact d.2 x hx
  rw [heq]
  refine isClosed_iUnion_of_finite fun d => ((IsClosed.isCompact ?_).image (hg d)).isClosed
  simp only [ofPred_forall]
  exact isClosed_biInter fun z _ =>
    isClosed_eq ((continuous_apply z).comp continuous_subtype_val) continuous_const

/-- The glued space of a finite gluing is compact. -/
theorem compactSpace_space : CompactSpace G.space :=
  Quot.compactSpace

/-- The glued space of a finite gluing is Hausdorff. -/
theorem t2Space_space : T2Space G.space :=
  (isQuotientMap_quot_mk (r := G.Glued)).t2Space_of_isClosed_ker G.isClosed_setOf_mk_eq

end TetrahedralGluing
