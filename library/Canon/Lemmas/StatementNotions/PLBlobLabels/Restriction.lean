import Canon.Lemmas.StatementNotions.PLBlobLabels.Maps
import Canon.Lemmas.StatementNotions.PLBlobs.Restriction

/-!
# Labelled diagrams on a disjoint union

A labelled diagram on a disjoint union restricts to the summands, and it is the union of its
restrictions.  So the labelled diagrams on a disjoint union are the tensor products of those on the
summands.

## Main results

* `PLBlob.LocalRelations.IsUnion.bijective`
-/

open Set Function PLTopology TensorProduct

universe w

noncomputable section

namespace PLBlob

variable {n : ℕ} {S : SystemOfFields (n + 1)}

namespace SystemOfFields

variable {K : Type w} [AddCommMonoid K] {D W : Manifold (n + 1)} {p : D → W} (hp : IsPart p)

theorem mapDomain_map_symm {X Y : Manifold (n + 1)} (e : X.Homeo Y) (u : S.Field X →₀ K) :
    (u.mapDomain (S.map e)).mapDomain (S.map e.symm) = u := by
  rw [← Finsupp.mapDomain_comp]
  refine (Finsupp.mapDomain_congr fun x _ => ?_).trans Finsupp.mapDomain_id
  exact S.restricts_homeo_iff.1 (S.restricts_map_symm e x)

/-- The labels of the blobs of a part `p : D → W`. -/
def pullLabels (w : ∀ c : Blob W, S.Field c.ball →₀ K) (b : Blob D) : S.Field b.ball →₀ K :=
  (w (b.push hp)).mapDomain (S.map (b.pushHomeo hp).symm)

theorem mapDomain_pullLabels (w : ∀ c : Blob W, S.Field c.ball →₀ K) (b : Blob D) :
    (S.pullLabels hp w b).mapDomain (S.map (b.pushHomeo hp)) = w (b.push hp) :=
  mapDomain_map_symm (b.pushHomeo hp).symm _

end SystemOfFields

namespace LocalRelations

open SystemOfFields

variable {K : Type w} [CommRing K] {U : LocalRelations S K} {X Y Z : Manifold (n + 1)} {i : X → Z}
  {j : Y → Z} (h : Manifold.IsSum i j) {C : Set (S.Field X.boundary)} {D : Set (S.Field Y.boundary)}
  {E : Set (S.Field Z.boundary)} {Q : Finset (Blob X)} {R : Finset (Blob Z)}
  (hQ : ∀ b, b ∈ Q ↔ b.push h.isPart ∈ R)
include hQ

theorem minimal_push_iff {b : Blob X} :
    Minimal (· ∈ R) (b.push h.isPart) ↔ Minimal (· ∈ Q) b := by
  refine ⟨fun hb => ⟨(hQ b).2 hb.1, fun c hc hcb => (Blob.push_le_push_iff h.isPart).1
    (hb.2 ((hQ c).1 hc) ((Blob.push_le_push_iff h.isPart).2 hcb))⟩,
      fun hb => ⟨(hQ b).1 hb.1, fun c hc hcb => ?_⟩⟩
  have hr : range c.map ⊆ range i := by
    obtain ⟨t, -, ht⟩ := id hcb
    rw [← ht, Blob.map_push]
    exact (range_comp_subset_range _ _).trans (range_comp_subset_range _ _)
  obtain ⟨c, rfl⟩ := Blob.exists_push_eq h hr
  exact (Blob.push_le_push_iff h.isPart).2
    (hb.2 ((hQ c).2 hc) ((Blob.push_le_push_iff h.isPart).1 hcb))

/-- A labelled diagram on a disjoint union restricts to the summands. -/
theorem IsDiagram.restrict {z w x} (hz : U.IsDiagram E R z w) (hx : S.Restricts i z x)
    (hxC : S.bd x ∈ C) : U.IsDiagram C Q x (S.pullLabels h.isPart w) := by
  have hc := hz.1.1.restrict h hx fun b => (hQ b).1
  refine ⟨⟨hc, hxC⟩, fun t ht => ?_⟩
  have h1 := hz.2 _ ((minimal_push_iff h hQ).2 ht)
  rw [U.relOn_push h.isPart hx hc ht.1] at h1
  obtain ⟨u, hu, hut⟩ := h1
  rw [pullLabels, ← hut]
  exact (congrArg (· ∈ U.relOn t x) (mapDomain_map_symm (t.pushHomeo h.isPart) u)).mpr hu

omit hQ

variable {Q' : Finset (Blob Y)} (hR : ∀ b, b ∈ R ↔
  (∃ a ∈ Q, a.push h.isPart = b) ∨ ∃ a ∈ Q', a.push (IsSum.symm h).isPart = b)

theorem push_ne_push (a : Blob X) (b : Blob Y) : b.push (IsSum.symm h).isPart ≠ a.push h.isPart :=
  fun e => (Blob.not_le_push h.isPart (Blob.range_map_push_subset h b) a).1 e.le

include hR in
theorem mem_left_iff (b : Blob X) : b ∈ Q ↔ b.push h.isPart ∈ R := by
  rw [hR]
  refine ⟨fun hb => .inl ⟨b, hb, rfl⟩, ?_⟩
  rintro (⟨a, ha, hab⟩ | ⟨a, -, hab⟩)
  · exact Blob.push_injective h.isPart hab ▸ ha
  · exact absurd hab (push_ne_push h b a)

include hR in
theorem mem_right_iff (b : Blob Y) : b ∈ Q' ↔ b.push (IsSum.symm h).isPart ∈ R :=
  mem_left_iff (IsSum.symm h) (fun b => (hR b).trans or_comm) b

include hR in
open Classical in
/-- Changing the field and the label on a twig in one summand. -/
theorem exists_linearMap_restrict
    (hE : ∀ x y z, S.Restricts i z x → S.Restricts j z y → S.bd z ∈ E → S.bd x ∈ C ∧ S.bd y ∈ D)
    {A : Type*} [AddCommGroup A] [Module K A] (β : U.Labels C Q →ₗ[K] U.Labels D Q' →ₗ[K] A)
    {F : S.Field Z → (∀ b : Blob Z, S.Field b.ball →₀ K) → A}
    (hF : ∀ x y z w, S.Restricts i z x → S.Restricts j z y → F z w =
      β (U.diagram C Q x (S.pullLabels h.isPart w))
        (U.diagram D Q' y (S.pullLabels (IsSum.symm h).isPart w)))
    {z w} (hz : U.IsDiagram E R z w) {a : Blob X} (ha : Minimal (· ∈ Q) a) :
    (∀ e, F (S.replace (a.push h.isPart) e z) w = F z w) ∧
      ∃ g : U.relOn (a.push h.isPart) z →ₗ[K] A, ∀ u, g u = F z (update w (a.push h.isPart) u) := by
  obtain ⟨⟨x, y⟩, rfl⟩ := (S.sumEquiv h).symm.surjective z
  obtain ⟨hx, hy⟩ := S.restricts_sumEquiv_symm h (x, y)
  obtain ⟨hxC, hyD⟩ := hE x y _ hx hy hz.1.2
  have dx := hz.restrict h (mem_left_iff h hR) hx hxC
  have dy := hz.restrict (IsSum.symm h) (mem_right_iff h hR) hy hyD
  refine ⟨fun e => ?_, ?_⟩
  · have H := isExtension_sum h (C := C) (C'' := univ) (fun _ _ _ _ _ _ _ => trivial) dy
      fun x => S.restricts_sumEquiv_symm h (x, y)
    have h1 := H.replace_push (R := R) (by simpa [Blob.pushEmb] using hR) dx ha
      (S.map (a.pushHomeo h.isPart).symm e)
    rw [show S.map (a.pushHomeo h.isPart) (S.map (a.pushHomeo h.isPart).symm e) = e from
      S.restricts_homeo_iff.1 (S.restricts_map_symm (a.pushHomeo h.isPart).symm e)] at h1
    have h2 := S.restricts_sumEquiv_symm h
      (S.replace a (S.map (a.pushHomeo h.isPart).symm e) x, y)
    rw [h1, hF _ _ _ _ h2.1 h2.2, hF _ _ _ _ hx hy, diagram_replace dx ha]
  · obtain ⟨f, hf⟩ := exists_linearMap dx ha
    refine ⟨β.flip (U.diagram D Q' y (S.pullLabels (IsSum.symm h).isPart w)) ∘ₗ f ∘ₗ
      (Finsupp.lmapDomain K K (S.map (a.pushHomeo h.isPart).symm)).restrict fun u hu => ?_,
        fun u => ?_⟩
    · rw [U.relOn_push h.isPart hx dx.1.1 ha.1] at hu
      obtain ⟨u, hu, rfl⟩ := hu
      exact (congrArg (· ∈ U.relOn a x) (mapDomain_map_symm (a.pushHomeo h.isPart) u)).mpr hu
    · rw [hF _ _ _ _ hx hy]
      refine congr(β $((hf _).trans (congrArg _ (funext fun b => ?_)))
        $(congrArg _ (funext fun b => ?_)))
      · obtain rfl | hb := eq_or_ne b a
        · rw [pullLabels, update_self, update_self]
          rfl
        · rw [pullLabels, update_of_ne hb, update_of_ne ((Blob.push_injective h.isPart).ne hb)]
          rfl
      · rw [pullLabels, pullLabels, update_of_ne (push_ne_push h a b)]

include hR in
/-- The restrictions of labelled diagrams to two summands, as a linear map. -/
theorem exists_restrict
    (hE : ∀ x y z, S.Restricts i z x → S.Restricts j z y → S.bd z ∈ E → S.bd x ∈ C ∧ S.bd y ∈ D)
    {A : Type*} [AddCommGroup A] [Module K A] (β : U.Labels C Q →ₗ[K] U.Labels D Q' →ₗ[K] A) :
    ∃ r : U.Labels E R →ₗ[K] A, ∀ x y z w, S.Restricts i z x → S.Restricts j z y →
      U.IsDiagram E R z w → r (U.diagram E R z w) =
        β (U.diagram C Q x (S.pullLabels h.isPart w))
          (U.diagram D Q' y (S.pullLabels (IsSum.symm h).isPart w)) := by
  let F (z : S.Field Z) (w : ∀ b : Blob Z, S.Field b.ball →₀ K) : A :=
    β (U.diagram C Q (S.sumEquiv h z).1 (S.pullLabels h.isPart w))
      (U.diagram D Q' (S.sumEquiv h z).2 (S.pullLabels (IsSum.symm h).isPart w))
  have hF (x y z w) (hx : S.Restricts i z x) (hy : S.Restricts j z y) : F z w =
      β (U.diagram C Q x (S.pullLabels h.isPart w))
        (U.diagram D Q' y (S.pullLabels (IsSum.symm h).isPart w)) := by
    rw [S.restricts_unique hx (S.restricts_left h z), S.restricts_unique hy (S.restricts_right h z)]
  have hm : U.IsMultilinear E R F := by
    refine fun z w hz => ⟨fun w' hw => ?_, fun t ht => ?_⟩
    · refine congr(β $(diagram_congr fun a ha => ?_) $(diagram_congr fun a ha => ?_))
      · rw [pullLabels, hw _ ((minimal_push_iff h (mem_left_iff h hR)).2 ha)]
        rfl
      · rw [pullLabels, hw _ ((minimal_push_iff (IsSum.symm h) (mem_right_iff h hR)).2 ha)]
        rfl
    · obtain ⟨a, -, rfl⟩ | ⟨a, -, rfl⟩ := (hR t).1 ht.1
      · exact exists_linearMap_restrict h hR hE β hF hz
          ((minimal_push_iff h (mem_left_iff h hR)).1 ht)
      · exact exists_linearMap_restrict (IsSum.symm h) (fun b => (hR b).trans or_comm)
          (fun y x z hy hx hz => (hE x y z hx hy hz).symm) β.flip
            (fun y x z w hy hx => hF x y z w hx hy) hz
              ((minimal_push_iff (IsSum.symm h) (mem_right_iff h hR)).1 ht)
  obtain ⟨r, hr⟩ := hm.exists_lift
  exact ⟨r, fun x y z w hx hy hz => (hr z w hz).trans (hF x y z w hx hy)⟩

include h hR in
/-- **The labelled diagrams on a disjoint union** are the tensor products of those on the summands.
-/
theorem IsUnion.bijective
    (hC : ∀ x y z, S.Restricts i z x → S.Restricts j z y → (S.bd z ∈ E ↔ S.bd x ∈ C ∧ S.bd y ∈ D))
    {f : U.Labels C Q →ₗ[K] U.Labels D Q' →ₗ[K] U.Labels E R} (hf : IsUnion i j f) :
    Bijective (TensorProduct.lift f) := by
  obtain ⟨r, hr⟩ := exists_restrict (U := U) h hR (fun x y z hx hy => (hC x y z hx hy).1)
    (TensorProduct.mk K (U.Labels C Q) (U.Labels D Q'))
  have hl (v : ∀ b : Blob X, S.Field b.ball →₀ K) (u : ∀ b : Blob Y, S.Field b.ball →₀ K) (a) :
      S.pushLabels i v (a.push h.isPart) + S.pushLabels j u (a.push h.isPart) =
        (v a).mapDomain (S.map (a.pushHomeo h.isPart)) := by
    rw [pushLabels_eq_zero (IsSum.symm h).isPart fun b => push_ne_push h a b, add_zero,
      pushLabels_push]
  have hr' (v : ∀ b : Blob X, S.Field b.ball →₀ K) (u : ∀ b : Blob Y, S.Field b.ball →₀ K) (a) :
      S.pushLabels i v (a.push (IsSum.symm h).isPart) +
        S.pushLabels j u (a.push (IsSum.symm h).isPart) =
          (u a).mapDomain (S.map (a.pushHomeo (IsSum.symm h).isPart)) := by
    rw [pushLabels_eq_zero h.isPart fun b => (push_ne_push h b a).symm, zero_add, pushLabels_push]
  have h₁ : r ∘ₗ TensorProduct.lift f = .id := by
    refine TensorProduct.ext (labels_hom_ext fun x v hx => labels_hom_ext fun y u hy => ?_)
    obtain ⟨z, hxz, hyz⟩ := S.exists_sum h x y
    have dz := isDiagram_union h (fun x y z hx hy hxC hyD => (hC x y z hx hy).2 ⟨hxC, hyD⟩) hR hx hy
      hxz hyz
    refine (congrArg r (hf x v y u z hx hy hxz hyz)).trans ((hr x y z _ hxz hyz dz).trans ?_)
    refine congr($(diagram_congr fun a _ => ?_) ⊗ₜ[K] $(diagram_congr fun a _ => ?_))
    · rw [pullLabels, hl, mapDomain_map_symm]
    · rw [pullLabels, hr', mapDomain_map_symm]
  have h₂ : TensorProduct.lift f ∘ₗ r = .id := by
    refine labels_hom_ext fun z w hz => ?_
    have hx := S.restricts_left h z
    have hy := S.restricts_right h z
    obtain ⟨hxC, hyD⟩ := (hC _ _ z hx hy).1 hz.1.2
    have dx := hz.restrict h (mem_left_iff h hR) hx hxC
    have dy := hz.restrict (IsSum.symm h) (mem_right_iff h hR) hy hyD
    refine (congrArg _ (hr _ _ z w hx hy hz)).trans ((hf _ _ _ _ z dx dy hx hy).trans
      (diagram_congr fun t ht => ?_))
    obtain ⟨a, -, rfl⟩ | ⟨a, -, rfl⟩ := (hR t).1 ht.1
    · rw [hl, mapDomain_pullLabels]
    · rw [hr', mapDomain_pullLabels]
  exact ⟨fun a b hab => (congr($h₁ a).symm.trans (congrArg r hab)).trans congr($h₁ b),
    fun a => ⟨r a, congr($h₂ a)⟩⟩

end LocalRelations

end PLBlob

end
