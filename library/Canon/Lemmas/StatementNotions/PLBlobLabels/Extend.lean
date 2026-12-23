import Canon.Lemmas.StatementNotions.PLBlobLabels.Forget
import Canon.Lemmas.StatementNotions.PLBlobs.Push

/-!
# Labelled diagrams on a part of a manifold

The labels of the blobs of a part `p : D → W` are labels of blobs of `W`.  If the fields on `D` are
extended to `W` by the same field outside, then labelled diagrams on `D`, together with fixed labels
of blobs outside `D`, give labelled diagrams on `W`, linearly and compatibly with forgetting blobs.

## Main definitions

* `PLBlob.SystemOfFields.pushLabels p v`: the labels `v` of the blobs of `D` as labels of blobs of
  `W`.

## Main results

* `PLBlob.LocalRelations.IsExtension.isMultilinear`, `PLBlob.LocalRelations.IsExtension.forget`.
-/

open Set Function PLTopology

universe w

noncomputable section

namespace PLBlob

variable {n : ℕ} {S : SystemOfFields (n + 1)} {D W : Manifold (n + 1)} {p : D → W}

namespace SystemOfFields

variable {K : Type w} [AddCommMonoid K]

open Classical in
variable (p) in
/-- The labels `v` of the blobs of the part `p : D → W`, as labels of the same blobs of `W`: they
are carried along by the homeomorphisms of the balls over `W`.  Other blobs get the label `0`. -/
def pushLabels (v : ∀ b : Blob D, S.Field b.ball →₀ K) (c : Blob W) : S.Field c.ball →₀ K :=
  if h : ∃ (b : Blob D) (e : b.ball.Homeo c.ball), c.map ∘ e = p ∘ b.map then
    (v h.choose).mapDomain (S.map h.choose_spec.choose)
  else 0

variable (hp : IsPart p) {v v' : ∀ b : Blob D, S.Field b.ball →₀ K}
include hp

theorem pushLabels_eq {b : Blob D} {c : Blob W} (e : b.ball.Homeo c.ball)
    (h : c.map ∘ e = p ∘ b.map) : S.pushLabels p v c = (v b).mapDomain (S.map e) := by
  have key (b' : Blob D) (e' : b'.ball.Homeo c.ball) (h' : c.map ∘ e' = p ∘ b'.map) :
      (v b').mapDomain (S.map e') = (v b).mapDomain (S.map e) := by
    obtain rfl : b' = b := Blob.push_injective hp
      (((Blob.push_eq_iff hp).2 ⟨e', h'⟩).trans ((Blob.push_eq_iff hp).2 ⟨e, h⟩).symm)
    have he : (e' : b'.ball → c.ball) = e := c.isPart_map.eq_of_comp_eq
      (GluingSequence.homeo e').isPart_proj e.isPL.continuous (h'.trans h.symm)
    rw [DFunLike.coe_injective he]
  have h' : ∃ (b : Blob D) (e : b.ball.Homeo c.ball), c.map ∘ e = p ∘ b.map := ⟨b, e, h⟩
  rw [pushLabels, dif_pos h']
  exact key _ _ h'.choose_spec.choose_spec

theorem pushLabels_push (b : Blob D) :
    S.pushLabels p v (b.push hp) = (v b).mapDomain (S.map (b.pushHomeo hp)) :=
  pushLabels_eq hp _ (b.map_comp_pushHomeo hp)

theorem pushLabels_eq_zero {c : Blob W} (h : ∀ b : Blob D, b.push hp ≠ c) :
    S.pushLabels p v c = 0 :=
  dif_neg fun ⟨b, e, he⟩ => h b ((Blob.push_eq_iff hp).2 ⟨e, he⟩)

end SystemOfFields

namespace LocalRelations

open SystemOfFields

variable {K : Type w} [CommRing K] (U : LocalRelations S K)

theorem relOn_push (hp : IsPart p) {Q : Finset (Blob D)} {x : S.Field D} {y : S.Field W}
    {b : Blob D} (hy : S.Restricts p y x) (hx : S.IsCut Q x) (hb : b ∈ Q) :
    U.relOn (b.push hp) y =
      (U.relOn b x).map (Finsupp.lmapDomain K K (S.map (b.pushHomeo hp))) := by
  rw [relOn, restrict_push hp hy hx hb, bd_map]
  exact (U.map_rel b.isBall_ball _ (b.pushHomeo hp) _).symm

section Extend

variable {U} {hp : IsPart p} {C : Set (S.Field D.boundary)} {C' : Set (S.Field W.boundary)}
  {O : Finset (Blob W)} {u : ∀ b : Blob W, S.Field b.ball →₀ K} {F : S.Field D → S.Field W}

variable (U hp C C' O u F) in
/-- The fields `F x` on `W` are the fields `x` on the part `p : D → W` with the same field outside,
and `u` are labels of a configuration `O` of blobs outside the part. -/
structure IsExtension : Prop where
  subset_closure : ∀ b ∈ O, range b.map ⊆ closure (range p)ᶜ
  label_eq_zero : ∀ b : Blob D, u (b.push hp) = 0
  restricts : ∀ x, S.bd x ∈ C → S.Restricts p (F x) x
  sameOutside : ∀ x x', S.bd x ∈ C → S.bd x = S.bd x' → S.SameOutside p (F x) (F x')
  bd_mem : ∀ x, S.bd x ∈ C → S.bd (F x) ∈ C'
  label_mem : ∀ x, S.bd x ∈ C → ∀ t, Minimal (· ∈ O) t → u t ∈ U.relOn t (F x)
  isCut : ∀ x, S.bd x ∈ C → ∀ (Q : Finset (Blob D)) (R : Finset (Blob W)), S.IsCut Q x →
    (∀ b ∈ R, (∃ a ∈ Q, a.push hp = b) ∨ b ∈ O) → S.IsCut R (F x)

namespace IsExtension

variable (h : U.IsExtension hp C C' O u F)
include h

theorem label_push (v) (b : Blob D) : S.pushLabels p v (b.push hp) + u (b.push hp) =
    (v b).mapDomain (S.map (b.pushHomeo hp)) := by
  rw [h.label_eq_zero, add_zero, pushLabels_push]

theorem label_of_mem (v) {c : Blob W} (hc : c ∈ O) : S.pushLabels p v c + u c = u c := by
  rw [pushLabels_eq_zero hp fun b hb => ?_, zero_add]
  exact (Blob.not_le_push hp (h.subset_closure c hc) b).2 hb.le

variable {Q : Finset (Blob D)} {R : Finset (Blob W)}
  (hR : ∀ b, b ∈ R ↔ (∃ a ∈ Q, a.push hp = b) ∨ b ∈ O)
include hR

theorem minimal_push_iff {b : Blob D} : Minimal (· ∈ R) (b.push hp) ↔ Minimal (· ∈ Q) b := by
  have h (a : Blob W) (ha : a ∈ O) := Blob.not_le_push hp (h.subset_closure a ha)
  constructor
  · rintro ⟨hb, h'⟩
    obtain ⟨a, ha, hab⟩ | hb := (hR _).1 hb
    · obtain rfl := Blob.push_injective hp hab
      exact ⟨ha, fun c hc hca => (Blob.push_le_push_iff hp).1
        (h' ((hR _).2 (.inl ⟨c, hc, rfl⟩)) ((Blob.push_le_push_iff hp).2 hca))⟩
    · exact absurd le_rfl (h _ hb b).1
  · rintro ⟨hb, h'⟩
    refine ⟨(hR _).2 (.inl ⟨b, hb, rfl⟩), fun c hc hcb => ?_⟩
    obtain ⟨a, ha, rfl⟩ | hc := (hR _).1 hc
    · exact (Blob.push_le_push_iff hp).2 (h' ha ((Blob.push_le_push_iff hp).1 hcb))
    · exact absurd hcb (h _ hc b).1

theorem exists_of_minimal {t : Blob W} (ht : Minimal (· ∈ R) t) :
    (∃ b, Minimal (· ∈ Q) b ∧ b.push hp = t) ∨ Minimal (· ∈ O) t := by
  obtain ⟨b, -, rfl⟩ | h' := (hR _).1 ht.1
  · exact .inl ⟨b, (h.minimal_push_iff hR).1 ht, rfl⟩
  · exact .inr ⟨h', fun c hc hct => ht.2 ((hR _).2 (.inr hc)) hct⟩

variable {x : S.Field D} {v : ∀ b : Blob D, S.Field b.ball →₀ K} (hx : U.IsDiagram C Q x v)
include hx

theorem replace_push {t : Blob D} (ht : Minimal (· ∈ Q) t) (e : S.Field t.ball) :
    S.replace (t.push hp) (S.map (t.pushHomeo hp) e) (F x) = F (S.replace t e x) :=
  SystemOfFields.replace_push hp hx.1.1 ht e
    (h.isCut x hx.1.2 Q R hx.1.1 fun b hb => (hR b).1 hb) ((hR _).2 (.inl ⟨t, ht.1, rfl⟩))
      (h.sameOutside x _ hx.1.2 (bd_replace t e x).symm) (h.restricts x hx.1.2)
        (h.restricts _ ((bd_replace t e x).symm ▸ hx.1.2))

theorem isDiagram : U.IsDiagram C' R (F x) fun c => S.pushLabels p v c + u c := by
  refine ⟨⟨h.isCut x hx.1.2 Q R hx.1.1 fun b hb => (hR b).1 hb, h.bd_mem x hx.1.2⟩, fun t ht => ?_⟩
  dsimp only
  obtain ⟨b, hb, rfl⟩ | ht := h.exists_of_minimal hR ht
  · rw [h.label_push, U.relOn_push hp (h.restricts x hx.1.2) hx.1.1 hb.1]
    exact Submodule.mem_map_of_mem (hx.2 b hb)
  · rw [h.label_of_mem v ht.1]
    exact h.label_mem x hx.1.2 t ht

omit hx in
/-- The labelled diagrams on `W` depend linearly on those on the part. -/
theorem isMultilinear :
    U.IsMultilinear C Q fun x v => U.diagram C' R (F x) fun c => S.pushLabels p v c + u c := by
  classical
  refine fun x v hx => ⟨fun v' hv => diagram_congr fun t ht => ?_, fun t ht => ⟨fun e => ?_, ?_⟩⟩
  · obtain ⟨b, hb, rfl⟩ | ht := h.exists_of_minimal hR ht
    · rw [h.label_push, h.label_push, hv b hb]
    · rw [h.label_of_mem v ht.1, h.label_of_mem v' ht.1]
  · dsimp only
    rw [← h.replace_push hR hx ht]
    exact diagram_replace (h.isDiagram hR hx) ((h.minimal_push_iff hR).2 ht) _
  · obtain ⟨g, hg⟩ := exists_linearMap (h.isDiagram hR hx) ((h.minimal_push_iff hR).2 ht)
    refine ⟨g ∘ₗ (Finsupp.lmapDomain K K (S.map (t.pushHomeo hp))).restrict fun w hw => ?_,
      fun w => (hg _).trans (diagram_congr fun c hc => ?_)⟩
    · rw [U.relOn_push hp (h.restricts x hx.1.2) hx.1.1 ht.1]
      exact Submodule.mem_map_of_mem hw
    · obtain ⟨b, hb, rfl⟩ | hc := h.exists_of_minimal hR hc
      · rw [h.label_push]
        obtain rfl | hbt := eq_or_ne b t
        · rw [update_self, update_self]
          rfl
        · rw [update_of_ne hbt, update_of_ne ((Blob.push_injective hp).ne hbt), h.label_push]
      · rw [h.label_of_mem _ hc.1, update_of_ne, h.label_of_mem _ hc.1]
        rintro rfl
        exact (Blob.not_le_push hp (h.subset_closure _ hc.1) t).1 le_rfl

/-- Extending labelled diagrams commutes with forgetting a blob. -/
theorem forget {P : Finset (Blob D)} {R' : Finset (Blob W)} {a : Blob D}
    {f : U.Labels C Q →ₗ[K] U.Labels C P} (hf : IsForget a f)
    {f' : U.Labels C' R →ₗ[K] U.Labels C' R'} (hf' : IsForget (a.push hp) f')
    (hQ : ∀ b, b ∈ Q ↔ b = a ∨ b ∈ P)
    (hR' : ∀ b, b ∈ R' ↔ (∃ a ∈ P, a.push hp = b) ∨ b ∈ O)
    {g : U.Labels C P →ₗ[K] U.Labels C' R'} (hg : ∀ x v, U.IsDiagram C P x v →
      g (U.diagram C P x v) = U.diagram C' R' (F x) fun c => S.pushLabels p v c + u c) :
    g (f (U.diagram C Q x v)) =
      f' (U.diagram C' R (F x) fun c => S.pushLabels p v c + u c) := by
  have hx' := h.isDiagram hR hx
  have hout {b} (hb : Minimal (· ∈ O) b) := (Blob.not_le_push hp (h.subset_closure b hb.1) a).2
  by_cases h' : Minimal (· ∈ Q) a ∧ ∀ b, Minimal (· ∈ P) b → ¬a < b
  · rw [hf.sum hx h'.1 h'.2, hf'.sum hx' ((h.minimal_push_iff hR).2 h'.1),
      h.label_push, Finsupp.sum_mapDomain_index, map_finsuppSum]
    · refine Finsupp.sum_congr fun e _ => ?_
      rw [map_smul, hg _ _ (isDiagram_replace hQ hx h'.1 h'.2 e), h.replace_push hR hx h'.1]
    · exact fun _ => zero_smul ..
    · exact fun _ _ _ => add_smul ..
    · intro b' hb' hab
      obtain ⟨b, hb, rfl⟩ | hb := h.exists_of_minimal hR' hb'
      · exact h'.2 b hb ((Blob.push_lt_push_iff hp).1 hab)
      · exact hout hb hab.le
  · replace h' (ha : Minimal (· ∈ Q) a) : ∃ b, Minimal (· ∈ P) b ∧ a < b := by simpa [ha] using h'
    rw [hf.glue hx h', hg _ _ (isDiagram_gluedLabels hQ hx), hf'.glue hx' fun ha => ?_]
    · refine diagram_congr fun b' hb' => ?_
      rw [gluedLabels]
      obtain ⟨b, hb, rfl⟩ | hb := h.exists_of_minimal hR' hb'
      · rw [h.label_push, h.label_push, h.label_push, gluedLabels]
        by_cases hab : a < b
        · have ha₀ := minimal_of_lt hQ hb hab
          rw [if_pos hab, if_pos ((Blob.push_lt_push_iff hp).2 hab), ← Finsupp.mapDomain_comp,
            ← Finsupp.mapDomain_comp]
          refine Finsupp.mapDomain_congr fun e _ => ?_
          rw [comp_apply, comp_apply, h.replace_push hR hx ha₀]
          exact (restrict_push hp (h.restricts _ ((bd_replace a e x).symm ▸ hx.1.2))
            (hx.1.1.replace ha₀ e) ((hQ b).2 (.inr hb.1))).symm
        · rw [if_neg hab, if_neg fun h => hab ((Blob.push_lt_push_iff hp).1 h)]
      · rw [h.label_of_mem _ hb.1, if_neg fun h' => hout hb h'.le, h.label_of_mem _ hb.1]
    · obtain ⟨b, hb, hab⟩ := h' ((h.minimal_push_iff hR).1 ha)
      exact ⟨b.push hp, (h.minimal_push_iff hR').2 hb, (Blob.push_lt_push_iff hp).2 hab⟩

end IsExtension

end Extend

end LocalRelations

end PLBlob

end
