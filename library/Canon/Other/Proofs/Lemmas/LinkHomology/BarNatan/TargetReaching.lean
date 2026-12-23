import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Flip
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Reduction
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Tubes
import Canon.Other.Proofs.LinkHomology.BarNatan.Undotted

/-!
# Cobordisms every component of which reaches one end

Births and saddles, in any surroundings, have on each component a circle of the target or a
vertical segment, and so have their composites. Where the target has no circles and its ends lie
on one boundary curve with those of the source, such a cobordism is a single component and so is
known from its degree: births and saddles between two arcs compose to the product or to a product
with handles, whatever their number and order. Upside down the same holds of saddles and deaths.

## Main definitions

* `Cobordism.ReachesTarget`, `Cobordism.ReachesEnd`.

## Main results

* `Cobordism.ReachesTarget.comp`;
* `Cobordism.ReachesTarget.eq_of_degree`, `Cobordism.ReachesEnd.eq_of_degree`.
-/

namespace Canon.BarNatan.Cobordism

open ComponentData Sum

variable {n : ℕ} {S T U : Smoothing n} {f g : Cobordism S T}

/-- Every component has a circle of the target or a vertical segment. -/
def ReachesTarget (f : Cobordism S T) : Prop :=
  ∀ p ∈ f.components, ∃ a, inr a ∈ p.boundary

/-- A composite of two cobordisms that reach their targets reaches its own. -/
theorem ReachesTarget.comp {g : Cobordism T U} (hf : f.ReachesTarget) (hg : g.ReachesTarget) :
    (f.comp g).ReachesTarget := by
  intro q hq
  obtain ⟨Q, hQ, rfl⟩ := Multiset.mem_map.1 hq
  set X := f.components.map (ComponentData.map (lowerIncl (U := U))) +
    g.components.map (ComponentData.map (upperIncl (S := S)))
  -- a piece of the upper layer has a label that survives
  have hupper : ∀ r ∈ g.components, ∀ b ∈ r.boundary, upperIncl b ∈ Q.boundary →
      ∃ a, outerIncl (inr a) ∈ Q.boundary := fun r hr b hb hbQ => by
    obtain ⟨a, ha⟩ := hg r hr
    exact ⟨a, mem_boundary_of_share hQ
      (Multiset.mem_add.2 (.inr (Multiset.mem_map_of_mem _ hr)))
      (Finset.mem_image_of_mem _ hb) (Finset.mem_image_of_mem _ ha) hbQ⟩
  suffices ∃ a, outerIncl (S := S) (T := T) (inr a) ∈ Q.boundary from
    this.imp fun _ h => (mem_comap_boundary _).2 h
  obtain ⟨k, hk⟩ : Q.boundary.Nonempty := nonempty_of_mem_amalgamate (X := X) (fun p hp => by
    rcases Multiset.mem_add.1 hp with hp | hp <;> obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 hp
    exacts [(hf r hr).elim fun a ha => ⟨_, Finset.mem_image_of_mem _ ha⟩,
      (hg r hr).elim fun a ha => ⟨_, Finset.mem_image_of_mem _ ha⟩]) hQ
  obtain ⟨p, hp, hkp⟩ := exists_mem_amalgamate_iff.1 ⟨Q, hQ, hk⟩
  rcases Multiset.mem_add.1 hp with hp' | hp' <;> obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 hp'
  · obtain ⟨a, ha⟩ := hf r hr
    have haQ : lowerIncl (inr a) ∈ Q.boundary :=
      mem_boundary_of_share hQ hp hkp (Finset.mem_image_of_mem _ ha) hk
    rcases a with c | i
    · obtain ⟨r', hr', hc⟩ := g.exists_mem_component (inl c)
      exact hupper r' hr' _ hc haQ
    · exact ⟨inr i, haQ⟩
  · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hkp
    exact hupper r hr b hb hk

/-- Without circles in the target and with all ends on one boundary curve, undotted cobordisms
that reach the target are told apart by their degrees. -/
theorem ReachesTarget.eq_of_degree [IsEmpty T.Circle]
    (hcurve : ∀ i j : Fin n, j ∈ closureUnder S.arc T.arc i) (hf : f.ReachesTarget)
    (hg : g.ReachesTarget) (hfu : f.IsUndotted) (hgu : g.IsUndotted)
    (hdeg : f.degree = g.degree) : f = g := by
  -- one component, with everything on it
  have hone : ∀ {h : Cobordism S T}, h.ReachesTarget → ∀ p ∈ h.components,
      p.boundary = Finset.univ ∧ h.components = {p} := by
    intro h hh p hp
    have hwall : ∀ {q}, q ∈ h.components → ∀ i : Fin n, inr (inr i) ∈ q.boundary := by
      intro q hq i
      obtain ⟨a, ha⟩ := hh q hq
      rcases a with c | j
      · exact isEmptyElim c
      · exact mem_walls.1 (closureUnder_subset_walls (h.isSurface q hq) (mem_walls.2 ha)
          (hcurve j i))
    obtain ⟨a, ha⟩ := hh p hp
    have hall : ∀ q ∈ h.components, q = p := fun q hq => by
      rcases a with c | j
      · exact isEmptyElim c
      · exact h.isSeparated.eq_of_mem hq hp (hwall hq j) ha
    refine ⟨Finset.eq_univ_iff_forall.2 fun b => ?_, ?_⟩
    · obtain ⟨q, hq, hb⟩ := h.exists_mem_component b
      exact hall q hq ▸ hb
    · have := h.filter_mem_eq hp ha
      rwa [Multiset.filter_eq_self.2 fun q hq => (hall q hq).symm ▸ ha] at this
  rcases eq_or_ne f.components 0 with hf0 | hf0
  · rcases eq_or_ne g.components 0 with hg0 | hg0
    · exact Cobordism.ext (hf0.trans hg0.symm)
    obtain ⟨p, hp⟩ := Multiset.exists_mem_of_ne_zero hg0
    obtain ⟨a, ha⟩ := hg p hp
    obtain ⟨q, hq, -⟩ := f.exists_mem_component (inr a)
    simp [hf0] at hq
  obtain ⟨p, hp⟩ := Multiset.exists_mem_of_ne_zero hf0
  obtain ⟨a, ha⟩ := hf p hp
  obtain ⟨q, hq, haq⟩ := g.exists_mem_component (inr a)
  obtain ⟨hpb, hpe⟩ := hone hf p hp
  obtain ⟨hqb, hqe⟩ := hone hg q hq
  have hd : p.degree = q.degree := by
    simpa [Cobordism.degree, hpe, hqe, hfu p hp, hgu q hq] using hdeg
  exact Cobordism.ext (by rw [hpe, hqe, show p = q from
    ComponentData.ext (hpb.trans hqb.symm) hd ((hfu p hp).trans (hgu q hq).symm)])

/-- Every component reaches the target (`true`) or the source (`false`). -/
def ReachesEnd (toTarget : Bool) (f : Cobordism S T) : Prop :=
  if toTarget then f.ReachesTarget else f.flip.ReachesTarget

/-- Composites reach the end that their factors reach. -/
theorem ReachesEnd.comp {g : Cobordism T U} {b : Bool} (hf : f.ReachesEnd b)
    (hg : g.ReachesEnd b) : (f.comp g).ReachesEnd b := by
  cases b
  · show (f.comp g).flip.ReachesTarget
    rw [flip_comp]
    exact ReachesTarget.comp hg hf
  · exact ReachesTarget.comp hf hg

/-- Without circles at either end a cobordism that reaches one end reaches both. -/
theorem ReachesEnd.of_isEmpty [IsEmpty S.Circle] [IsEmpty T.Circle] {b : Bool}
    (hf : f.ReachesEnd b) (b' : Bool) : f.ReachesEnd b' := by
  have key : ∀ {S T : Smoothing n} [IsEmpty T.Circle] {f : Cobordism S T},
      f.ReachesTarget → f.flip.ReachesTarget := by
    intro S T _ f hf p hp
    obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.1 hp
    obtain ⟨a, ha⟩ := hf q hq
    rcases a with c | i
    exacts [isEmptyElim c, ⟨inr i, Finset.mem_image.2 ⟨_, ha, rfl⟩⟩]
  cases b <;> cases b'
  exacts [hf, flip_flip f ▸ key hf, key hf, hf]

theorem degree_flip (f : Cobordism S T) : f.flip.degree = f.degree := by
  simp [Cobordism.degree, Function.comp_def]

/-- Without circles at either end and with all ends on one boundary curve, undotted cobordisms
that reach one end are told apart by their degrees. -/
theorem ReachesEnd.eq_of_degree [IsEmpty S.Circle] [IsEmpty T.Circle] {b : Bool}
    (hcurve : ∀ i j : Fin n, j ∈ closureUnder S.arc T.arc i) (hf : f.ReachesEnd b)
    (hg : g.ReachesEnd b) (hfu : f.IsUndotted) (hgu : g.IsUndotted)
    (hdeg : f.degree = g.degree) : f = g := by
  cases b
  · have h := ReachesTarget.eq_of_degree (f := f.flip) (g := g.flip) (fun i j => ?_) hf hg
      (flip_dots hfu) (flip_dots hgu) (by rw [degree_flip, degree_flip, hdeg])
    · rw [← flip_flip f, h, flip_flip]
    · have := hcurve i j
      rw [mem_closureUnder_iff S.arc.injective T.arc.injective] at this
      rw [mem_closureUnder_iff T.arc.injective S.arc.injective]
      exact Relation.EqvGen.mono (fun _ _ => Or.symm) _ _ this
  · exact ReachesTarget.eq_of_degree hcurve hf hg hfu hgu hdeg

end Canon.BarNatan.Cobordism
