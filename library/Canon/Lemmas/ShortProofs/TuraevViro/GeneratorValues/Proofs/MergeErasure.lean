/-
The decompositions between the two surfaces of a merge.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.Proofs.FlipErasure

/-!
# The decompositions between the two surfaces of a merge

When three triangles at a vertex `x` become the triangle `abc`, the second surface is reached
from the first in three moves: the edge `xa` is erased, then the vertex `x`, then the edge that
is left between `b` and `c` beside the old one.

## Main results

* `IsBistellar.exists_dart_face_merge`: a dart at the merged vertex with one of the three
  triangles on its left.
* `IsBistellar.exists_mergeErasure`: the moves, by their darts, with orientations, first sides
  and colours for the first one.
-/

universe u

noncomputable section

namespace ShortProofs.TuraevViroExtended

open Function StringNet PreAbstractSimplicialComplex TuraevViro

variable {n n' : ℕ} {ι : Type} {K : PreAbstractSimplicialComplex (Fin n)}
  {P : Set (Fin 3 → Fin n)} {v : ι → Fin n} {K' : PreAbstractSimplicialComplex (Fin n')}
  {P' : Set (Fin 3 → Fin n')} {v' : ι → Fin n'} {S : DiscClosure K P v}
  {S' : DiscClosure K' P' v'}

namespace IsBistellar

variable {a b c x : Fin n} {φ : Fin n' → Fin n} (h : IsBistellar K K' {a, b, c} {x} φ)

include h

/-- The four vertices of a merge are different. -/
theorem merge_ne : a ≠ b ∧ a ≠ c ∧ a ≠ x ∧ b ≠ c ∧ b ≠ x ∧ c ≠ x := by
  have key : ∀ p q r : Fin n, ({a, b, c} ∪ {x} : Finset (Fin n)) ⊆ {p, q, r} → False :=
    fun p q r hs => by
      have := ((Finset.card_le_card hs).trans Finset.card_le_three).trans' h.card_union.ge
      omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rintro rfl
  exacts [key a c x (by simp),
    key a b x (by simp [Finset.insert_subset_iff]), key a b c (by simp [Finset.insert_subset_iff]),
    key a b x (by simp), key a b c (by simp [Finset.insert_subset_iff]),
    key a b c (by simp)]

include S' in
/-- The merged vertex is not in the second surface. -/
theorem merge_notMem_range : x ∉ Set.range φ := by
  obtain ⟨-, -, hax, -, -, -⟩ := h.merge_ne
  rintro ⟨p, hp⟩
  obtain ⟨e, he⟩ := S'.vert_surjective p
  have hp' : {p} ∈ K'.faces := mem_faces_of_subset e.2.2 (by simp [he])
    (Finset.singleton_nonempty _)
  rcases h.mem_or_subset hp' with ⟨-, hx⟩ | ⟨hA, -⟩
  · exact hx (by simp [hp])
  · have := hA (show a ∈ ({a, b, c} : Finset (Fin n)) by simp)
    simp [hp, hax] at this

/-- Every other vertex is in the second surface. -/
theorem merge_mem_range {i : Fin n} (hi : i ≠ x) : i ∈ Set.range φ :=
  by_contra fun hn => hi (Finset.singleton_inj.1 (h.eq_singleton i hn)).symm

/-- A dart at the merged vertex with one of the triangles beside it on its left. -/
theorem exists_dart_face_merge :
    ∃ (e : K.Dart) (t : K.OrdTriangle), S.face e = Sum.inl t ∧
      triangleVertices t = {x, a, b} ∧ (e.1 = (x, a) ∨ e.1 = (x, b)) := by
  obtain ⟨hab, hac, hax, hbc, hbx, hcx⟩ := h.merge_ne
  have herase : (({a, b, c} : Finset _) ∪ {x}).erase c = {x, a, b} := by ext; simp; grind
  have htri := herase ▸ h.facet_mem c (by simp)
  obtain ⟨t, ht⟩ := exists_triangleVertices_eq htri
    (Finset.card_eq_three.2 ⟨x, a, b, hax.symm, hbx.symm, hab, rfl⟩)
  let e : K.Dart := ⟨(x, a), hax.symm, mem_faces_of_subset htri
    (by simp [Finset.insert_subset_iff]) (Finset.insert_nonempty _ _)⟩
  rcases face_eq_or_face_swap_eq S (d := e) (t := t)
    (by rw [ht]; simp [e, Finset.insert_subset_iff]) with h' | h'
  · exact ⟨e, t, h', ht, Or.inl rfl⟩
  obtain ⟨hu, -, -⟩ := triangle_next S h' (z := b) (by rw [ht]; simp) hab.symm hbx
  exact ⟨_, t, ((S.face_eq_iff _ _).2 ⟨1, by rw [zpow_one]⟩).symm.trans h', ht, Or.inr hu⟩

omit h in
/-- A kept triangle of a merge. -/
theorem exists_merged_triangle (h : IsBistellar K K' {a, b, c} {x} φ)
    (hpos : ∀ t : Fin 3 → Fin n', StrictMono t → Finset.univ.image (φ ∘ t) ∈ K.faces →
      (t ∈ P' ↔ φ ∘ t ∈ P)) {t : K.OrdTriangle} (ht : x ∉ triangleVertices t) :
    ∃ t' : K'.OrdTriangle, (φ t'.1.1 = t.1.1 ∧ φ t'.1.2.1 = t.1.2.1 ∧ φ t'.1.2.2 = t.1.2.2) ∧
      (![t'.1.1, t'.1.2.1, t'.1.2.2] ∈ P' ↔ ![t.1.1, t.1.2.1, t.1.2.2] ∈ P) := by
  classical
  have hne := ht
  simp only [triangleVertices, Finset.mem_insert, Finset.mem_singleton, not_or] at hne
  obtain ⟨p, hp⟩ := h.merge_mem_range (Ne.symm hne.1)
  obtain ⟨q, hq⟩ := h.merge_mem_range (Ne.symm hne.2.1)
  obtain ⟨r, hr⟩ := h.merge_mem_range (Ne.symm hne.2.2)
  have himg : ({p, q, r} : Finset (Fin n')).image φ = triangleVertices t := by
    simp [triangleVertices, hp, hq, hr]
  let t' : K'.OrdTriangle := ⟨(p, q, r),
    h.strictMono.lt_iff_lt.1 (by rw [hp, hq]; exact t.2.1),
    h.strictMono.lt_iff_lt.1 (by rw [hq, hr]; exact t.2.2.1),
    (h.faces_iff _).2 (Or.inl ⟨himg ▸ t.2.2.2, by
      rw [himg, Finset.singleton_subset_iff]; exact ht⟩)⟩
  have hcomp : φ ∘ ![p, q, r] = ![t.1.1, t.1.2.1, t.1.2.2] := by
    funext i; fin_cases i <;> assumption
  have hu : Finset.univ.image (φ ∘ ![p, q, r]) = triangleVertices t := by
    rw [hcomp]; ext z; simp [triangleVertices, Fin.exists_fin_succ, eq_comm]
  refine ⟨t', ⟨hp, hq, hr⟩, ?_⟩
  rw [hpos _ (Fin.strictMono_iff_lt_succ.2 fun i => by
    fin_cases i; exacts [t'.2.1, t'.2.2.1]) (hu ▸ t.2.2.2), hcomp]

open Classical in
/-- **The moves of a merge.**  With `xab` to the left of `xa`, the edge `xa` is erased from the
first surface, then the vertex `x`, then the edge left from `b` to `c` beside the old one, and
the second surface remains.  The first move has matching orientations and first sides, with
the discs at their marked points, and the colours of the discs pass to it. -/
theorem exists_mergeErasure
    (hpos : ∀ t : Fin 3 → Fin n', StrictMono t → Finset.univ.image (φ ∘ t) ∈ K.faces →
      (t ∈ P' ↔ φ ∘ t ∈ P))
    (hdisc : ∀ j, (walk S'.toMap (S'.base.1 (Sum.inr j))).map (fun y => (φ y.1.1, φ y.1.2)) =
      (walk S.toMap (S.base.1 (Sum.inr j))).map fun y => (y.1.1, y.1.2))
    {dT : K.Dart} {tc : K.OrdTriangle} (hdT : dT.1 = (x, a))
    (htc : S.face dT = Sum.inl tc) (hc : triangleVertices tc = {x, a, b}) :
    ∃ (D₀ V₀ E₀ F₀ : Type) (_ : Finite D₀) (M₀ : CombinatorialMapB D₀ V₀ E₀ F₀)
      (o₀ : StringNet.Orientation M₀) (ι₁ : D₀ → K.Dart)
      (b₁ : {b : K.OrdTriangle ⊕ ι → K.Dart // ∀ f, S.toMap.face (b f) = f})
      (b₀ : {b : F₀ → D₀ // ∀ f, M₀.face (b f) = f})
      (hc₁ : EraseCompatible S.toMap M₀ ι₁ dT S.orientation o₀ b₁.1 b₀.1)
      (D₁ V₁ E₁ F₁ : Type) (_ : Finite D₁) (M₁ : CombinatorialMapB D₁ V₁ E₁ F₁)
      (ιv : D₁ → D₀) (dv : D₀) (ιe : K'.Dart → D₁) (xe : D₁),
      (M₀.IsVertexErasure M₁ ιv dv ∧ M₁.IsEdgeErasure S'.toMap ιe xe) ∧
      (((S.rot⁻¹ * Dart.flip K) dT).1 = (a, b) ∧
        ((S.rot⁻¹ * Dart.flip K) (S.toMap.flip dT)).1 = (x, c)) ∧
      ((ι₁ (ιv xe)).1 = (b, x) ∧ (ι₁ (ιv (M₁.flip xe))).1 = (c, x)) ∧
      (∀ y, φ y.1.1 = (ι₁ (ιv (ιe y))).1.1 ∧ φ y.1.2 = (ι₁ (ιv (ιe y))).1.2) ∧
      (∀ j, S.base.1 (Sum.inr j) = b₁.1 (Sum.inr j)) ∧
      ∀ {α : Type u} (Y : ι → α), ∃ Y₀ : F₀ → Option α,
        (∀ f, Sum.elim (fun _ => none) (fun j => some (Y j)) f = Y₀ (hc₁.1.faceMap f)) ∧
        Y₀ (hc₁.1.faceMap (S.toMap.face dT)) = none := by
  obtain ⟨hab, hac, hax, hbc, hbx, hcx⟩ := h.merge_ne
  have hxr := h.merge_notMem_range (S' := S')
  set N := S.rot⁻¹ * Dart.flip K with hN
  set N' := S'.rot⁻¹ * Dart.flip K' with hN'
  have hrot : ∀ w, S.rot (N w) = Dart.flip K w := fun w => by
    simp [hN, Equiv.Perm.mul_apply]
  have hrot' : ∀ w, S'.rot (N' w) = Dart.flip K' w := fun w => by
    simp [hN', Equiv.Perm.mul_apply]
  have hflip : ∀ w : K.Dart, (Dart.flip K w).1 = (w.1.2, w.1.1) := fun w => rfl
  have hflip' : ∀ w : K'.Dart, (Dart.flip K' w).1 = (w.1.2, w.1.1) := fun w => rfl
  have he' : ∀ {y z : K'.Dart}, φ y.1.1 = φ z.1.1 → φ y.1.2 = φ z.1.2 → y = z := fun e₁ e₂ =>
    Subtype.ext (Prod.ext (h.strictMono.injective e₁) (h.strictMono.injective e₂))
  have hU : ∀ s ∈ K.faces, x ∈ s → s ⊆ {a, b, c, x} := fun s hs hx =>
    (h.subset_union s hs (Finset.singleton_subset_iff.2 hx)).trans
      (by simp)
  -- the three triangles
  obtain ⟨s₂₁, s₃₁, hs₃⟩ := triangle_next S htc (z := b) (by rw [hc]; simp)
    (by rw [hdT]; exact hbx) (by rw [hdT]; exact hab.symm)
  rw [hdT] at s₂₁ s₃₁
  set s₂ := N dT
  set s₃ := N s₂
  have hfs₂ : S.face s₂ = Sum.inl tc :=
    ((S.face_eq_iff _ _).2 ⟨1, by rw [zpow_one]⟩).symm.trans htc
  have hfs₃ : S.face s₃ = Sum.inl tc :=
    ((S.face_eq_iff _ _).2 ⟨1, by rw [zpow_one]⟩).symm.trans hfs₂
  set r₁ := Dart.flip K dT with hr₁
  have r₁₁ : r₁.1 = (a, x) := by rw [hr₁, hflip, hdT]
  obtain ⟨td, htd⟩ := exists_triangleVertices_eq (K := K) (s := {a, x, c})
    (mem_faces_of_subset (h.facet_mem b (by simp))
      (by simp [Finset.insert_subset_iff, hab, hbx.symm, hbc.symm]) (Finset.insert_nonempty _ _))
    (Finset.card_eq_three.2 ⟨a, x, c, hax, hac, hcx.symm, rfl⟩)
  obtain ⟨ta, hta⟩ := exists_triangleVertices_eq (K := K) (s := {x, b, c})
    (mem_faces_of_subset (h.facet_mem a (by simp))
      (by simp [Finset.insert_subset_iff, hab.symm, hax.symm, hac.symm])
      (Finset.insert_nonempty _ _))
    (Finset.card_eq_three.2 ⟨x, b, c, hbx.symm, hcx.symm, hbc, rfl⟩)
  have hcd : tc ≠ td := fun e => by
    have : b ∈ ({a, x, c} : Finset (Fin n)) := by rw [← htd, ← e, hc]; simp
    simp [hab.symm, hbx, hbc] at this
  have hca : tc ≠ ta := fun e => by
    have : a ∈ ({x, b, c} : Finset (Fin n)) := by rw [← hta, ← e, hc]; simp
    simp [hab, hax, hac] at this
  have hda : ta ≠ td := fun e => by
    have : a ∈ ({x, b, c} : Finset (Fin n)) := by rw [← hta, e, htd]; simp
    simp [hab, hax, hac] at this
  have htd₁ : S.face r₁ = Sum.inl td :=
    (face_eq_or_face_swap_eq S (d := dT) (t := td)
      (by rw [htd, hdT]; simp [Finset.insert_subset_iff])).resolve_left
      fun e => hcd (Sum.inl.inj (htc.symm.trans e))
  obtain ⟨r₂₁, r₃₁, hr₃⟩ := triangle_next S htd₁ (z := c) (by rw [htd]; simp)
    (by rw [r₁₁]; exact hac.symm) (by rw [r₁₁]; exact hcx)
  rw [r₁₁] at r₂₁ r₃₁
  set r₂ := N r₁
  set r₃ := N r₂
  set q₁ := Dart.flip K s₃ with hq₁
  have q₁₁ : q₁.1 = (x, b) := by rw [hq₁, hflip, s₃₁]
  have hta₁ : S.face q₁ = Sum.inl ta :=
    (face_eq_or_face_swap_eq S (d := s₃) (t := ta)
      (by rw [hta, s₃₁]; simp [Finset.insert_subset_iff])).resolve_left
      fun e => hca (Sum.inl.inj (hfs₃.symm.trans e))
  obtain ⟨q₂₁, q₃₁, hq₃⟩ := triangle_next S hta₁ (z := c) (by rw [hta]; simp)
    (by rw [q₁₁]; exact hcx) (by rw [q₁₁]; exact hbc.symm)
  rw [q₁₁] at q₂₁ q₃₁
  set q₂ := N q₁
  set q₃ := N q₂
  have hfr₂ : S.face r₂ = Sum.inl td :=
    ((S.face_eq_iff _ _).2 ⟨1, by rw [zpow_one]⟩).symm.trans htd₁
  have hfq₃ : S.face q₃ = Sum.inl ta :=
    ((S.face_eq_iff _ _).2 ⟨2, rfl⟩).symm.trans hta₁
  -- the darts at `x`
  have hsix : ∀ w : K.Dart, w.1.1 = x ∨ w.1.2 = x →
      w = dT ∨ w = r₁ ∨ w = q₁ ∨ w = s₃ ∨ w = r₂ ∨ w = q₃ := by
    intro w hw
    have hs := hU _ w.2.2 (by rcases hw with e | e <;> simp [e])
    have h₁ := hs (Finset.mem_insert_self _ _)
    have h₂ := hs (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    have hne := w.2.1
    simp only [Finset.mem_insert, Finset.mem_singleton] at h₁ h₂
    rcases hw with e | e
    · rcases h₂ with e' | e' | e' | e'
      exacts [Or.inl (Subtype.ext (hdT ▸ Prod.ext e e')),
        Or.inr (Or.inr (Or.inl (Subtype.ext (q₁₁ ▸ Prod.ext e e')))),
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Subtype.ext (r₂₁ ▸ Prod.ext e e')))))),
        absurd (e.trans e'.symm) hne]
    · rcases h₁ with e' | e' | e' | e'
      exacts [Or.inr (Or.inl (Subtype.ext (r₁₁ ▸ Prod.ext e' e))),
        Or.inr (Or.inr (Or.inr (Or.inl (Subtype.ext (s₃₁ ▸ Prod.ext e' e))))),
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Subtype.ext (q₃₁ ▸ Prod.ext e' e)))))),
        absurd (e'.trans e.symm) hne]
  have hsixface : ∀ w : K.Dart, w.1.1 = x ∨ w.1.2 = x →
      S.face w = Sum.inl tc ∨ S.face w = Sum.inl td ∨ S.face w = Sum.inl ta := fun w hw => by
    rcases hsix w hw with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [Or.inl htc, Or.inr (Or.inl htd₁), Or.inr (Or.inr hta₁), Or.inl hfs₃,
      Or.inr (Or.inl hfr₂), Or.inr (Or.inr hfq₃)]
  have hxface : ∀ {w : K.Dart} {t : K.OrdTriangle}, S.face w = Sum.inl t →
      x ∈ triangleVertices t → t = tc ∨ t = td ∨ t = ta := by
    intro w t hw hx
    obtain ⟨-, hw₁, -, -, hset⟩ := triangle_cycle S hw
    rw [triangleVertices, ← hset] at hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    obtain ⟨w', hw', hx'⟩ : ∃ w', S.face w' = Sum.inl t ∧ (w'.1.1 = x ∨ w'.1.2 = x) := by
      rcases hx with e | e | e
      exacts [⟨w, hw, Or.inl e.symm⟩, ⟨w, hw, Or.inr e.symm⟩,
        ⟨_, ((S.face_eq_iff _ _).2 ⟨1, by rw [zpow_one]⟩).symm.trans hw, Or.inr e.symm⟩]
    exact (hsixface w' hx').imp (fun e => Sum.inl.inj (hw'.symm.trans e))
      (Or.imp (fun e => Sum.inl.inj (hw'.symm.trans e)) fun e => Sum.inl.inj (hw'.symm.trans e))
  -- the triangle of the second surface
  obtain ⟨pa, hpa⟩ := h.merge_mem_range hax
  obtain ⟨pb, hpb⟩ := h.merge_mem_range hbx
  obtain ⟨pc, hpc⟩ := h.merge_mem_range hcx
  have hpab : ({pa, pb} : Finset (Fin n')).image φ = {s₂.1.1, s₂.1.2} := by
    rw [Finset.image_insert, Finset.image_singleton, hpa, hpb, s₂₁]
  let u₁ : K'.Dart := ⟨(pa, pb), fun e => hab (hpa ▸ hpb ▸ congrArg φ e),
    (h.faces_iff _).2 (Or.inl ⟨hpab ▸ s₂.2.2, by
      rw [hpab, s₂₁]; simp [hax.symm, hbx.symm]⟩)⟩
  have habc : ({pa, pb, pc} : Finset (Fin n')).image φ = {a, b, c} := by simp [hpa, hpb, hpc]
  obtain ⟨τ, hτ⟩ := exists_triangleVertices_eq (K := K') (s := {pa, pb, pc})
    ((h.faces_iff _).2 (Or.inr ⟨Finset.insert_nonempty _ _, x, Finset.mem_singleton_self x, by
      rw [habc]; simp [Finset.insert_subset_iff, hax, hbx, hcx]⟩))
    (by rw [← Finset.card_image_of_injective _ h.strictMono.injective, habc]
        exact Finset.card_eq_three.2 ⟨a, b, c, hab, hac, hbc, rfl⟩)
  have hu₁τ : S'.face u₁ = Sum.inl τ := by
    refine (face_eq_or_face_swap_eq S' (d := u₁) (t := τ)
      (by rw [hτ]; simp [u₁, Finset.insert_subset_iff])).resolve_right fun hsw => ?_
    have hsx : ∀ t, S.face s₂.swap = Sum.inl t → x ∉ triangleVertices t := fun t ht hx => by
      have hb : ({s₂.swap.1.1, s₂.swap.1.2} : Finset (Fin n)) ⊆ triangleVertices t :=
        pair_subset_of_face S ht
      rw [show s₂.swap.1 = (b, a) from by
        show (s₂.1.2, s₂.1.1) = _; rw [s₂₁]] at hb
      rcases hxface ht hx with rfl | rfl | rfl
      · exact face_ne_face_swap S hfs₂ ht
      · have := hb (Finset.mem_insert_self b _)
        simp [htd, hab.symm, hbx, hbc] at this
      · have := hb (Finset.mem_insert_of_mem (Finset.mem_singleton_self a))
        simp [hta, hab, hax, hac] at this
    have hs₂s : φ u₁.swap.1.1 = s₂.swap.1.1 ∧ φ u₁.swap.1.2 = s₂.swap.1.2 :=
      ⟨hpb.trans (by show b = s₂.1.2; rw [s₂₁]), hpa.trans (by show a = s₂.1.1; rw [s₂₁])⟩
    rcases hw : S.face s₂.swap with t | j
    · obtain ⟨n₁, n₂⟩ := next_eq_of_renamed h.strictMono hdisc hs₂s.1 hs₂s.2
        fun t' ht' => exists_merged_triangle h hpos (hsx t' ht')
      obtain ⟨k₁, -, -⟩ := triangle_next S' hsw (z := pc) (by rw [hτ]; simp)
        (fun e => hbc (by rw [← hpb, ← hpc]; exact congrArg φ e.symm))
        (fun e => hac (by rw [← hpa, ← hpc]; exact congrArg φ e.symm))
      rw [k₁] at n₂
      obtain ⟨-, -, -, -, hset⟩ := triangle_cycle S hw
      refine h.notMem ?_
      convert t.2.2.2 using 1
      rw [← hset, ← n₂, ← hs₂s.1, ← hs₂s.2]
      show _ = ({φ pb, φ pa, φ pc} : Finset (Fin n))
      rw [hpa, hpb, hpc]
      exact Finset.insert_comm a b {c}
    · have hmem : (s₂.swap.1.1, s₂.swap.1.2) ∈
          (walk S.toMap (S.base.1 (Sum.inr j))).map fun y => (y.1.1, y.1.2) :=
        List.mem_map.2 ⟨s₂.swap, (mem_walk_base_iff S.toMap S.base.2 _ _).2 hw, rfl⟩
      rw [← hdisc] at hmem
      obtain ⟨y, hy, hye⟩ := List.mem_map.1 hmem
      obtain ⟨e₁, e₂⟩ := Prod.mk.inj hye
      obtain rfl : y = u₁.swap := he' (e₁.trans hs₂s.1.symm) (e₂.trans hs₂s.2.symm)
      exact Sum.inl_ne_inr (hsw.symm.trans ((mem_walk_base_iff S'.toMap S'.base.2 _ _).1 hy))
  obtain ⟨u₂₁, u₃₁, hu₃⟩ := triangle_next S' hu₁τ (z := pc) (by rw [hτ]; simp)
    (fun e => hac (by rw [← hpa, ← hpc]; exact congrArg φ e.symm))
    (fun e => hbc (by rw [← hpb, ← hpc]; exact congrArg φ e.symm))
  set u₂ := N' u₁
  set u₃ := N' u₂
  -- the first move
  obtain ⟨D₀, V₀, E₀, F₀, hfin, M₀, ι₁, hE₁⟩ := CombinatorialMapB.exists_isEdgeErasure S.toMap
    (d := dT) (show dT.1.1 ≠ (Dart.flip K dT).1.1 from dT.2.1)
    (show S.face dT ≠ S.face dT.swap from htc ▸ (face_ne_face_swap S htc).symm)
  have hmem₁ : ∀ y, y ∈ Set.range ι₁ ↔ y ≠ dT ∧ y ≠ r₁ := fun y => by
    rw [hE₁.range_eq, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    rfl
  have hne₁ : ∀ {y : K.Dart} {p q : Fin n}, y.1 = (p, q) → (p, q) ≠ (x, a) → (p, q) ≠ (a, x) →
      y ∈ Set.range ι₁ := fun hy h₁ h₂ => (hmem₁ _).2
    ⟨fun e => h₁ (by rw [← hy, e, hdT]), fun e => h₂ (by rw [← hy, e, r₁₁])⟩
  -- the vertex left with two edges
  obtain ⟨dv, hdv⟩ := hne₁ q₁₁ (by simp [hab.symm]) (by simp [hax.symm])
  have hv₁ : ι₁ (M₀.rot dv) = r₂ := by
    refine rot_eq_of_first hE₁ (hne₁ r₂₁ (by simp [hac.symm]) (by simp [hax.symm])) (Or.inl ?_)
    show S.rot (ι₁ dv) = r₂
    rw [hdv, show q₁ = N q₃ from hq₃.symm, hrot]
    exact Subtype.ext (by rw [hflip, q₃₁, r₂₁])
  have hv₂ : ι₁ (M₀.rot (M₀.rot dv)) = q₁ := by
    refine rot_eq_of_first hE₁ (hne₁ q₁₁ (by simp [hab.symm]) (by simp [hax.symm]))
      (Or.inr ⟨?_, ?_⟩)
    · show S.rot (ι₁ (M₀.rot dv)) ∉ _
      rw [hv₁, hrot]
      exact fun h' => ((hmem₁ _).1 h').1 (Dart.swap_swap dT)
    · show S.rot (S.rot (ι₁ (M₀.rot dv))) = q₁
      rw [hv₁, hrot, show Dart.flip K r₁ = N s₃ from (Dart.swap_swap dT).trans hs₃.symm, hrot]
  have hv₀ : ι₁ (M₀.flip dv) = s₃ := by
    rw [hE₁.flip_apply, hdv]; exact Dart.swap_swap s₃
  have hvflip : ι₁ (M₀.flip (M₀.rot dv)) = q₃ := by
    rw [hE₁.flip_apply, hv₁]; exact Subtype.ext (by
      show (r₂.1.2, r₂.1.1) = q₃.1; rw [r₂₁, q₃₁])
  obtain ⟨D₁, V₁, E₁, F₁, hfin₁, M₁, ιv, hV⟩ := CombinatorialMapB.exists_isVertexErasure M₀
    (d := dv) (hE₁.injective (hv₂.trans hdv.symm))
    (fun e => hbc (by
      have := congrArg ι₁ e; rw [hv₁, hdv] at this
      simpa [r₂₁, q₁₁] using (congrArg (·.1.2) this).symm))
    (fun e => hbx (by
      have := congrArg ι₁ e; rw [hv₁, hv₀] at this
      simpa [r₂₁, s₃₁] using (congrArg (·.1.1) this).symm))
  have hpinj : Injective fun u => ι₁ (ιv u) := hE₁.injective.comp hV.injective
  have hrotv : ∀ {u : D₁} {z : K.Dart}, z ∈ Set.range ι₁ → (S.rot (ι₁ (ιv u)) = z ∨
      S.rot (ι₁ (ιv u)) ∉ Set.range ι₁ ∧ S.rot (S.rot (ι₁ (ιv u))) = z) →
      ι₁ (ιv (M₁.rot u)) = z := fun hz hstep => by
    rw [hV.rot_apply]; exact rot_eq_of_first hE₁ hz hstep
  have hmem : ∀ {y : K.Dart}, y ≠ dT → y ≠ r₁ → y ≠ q₁ → y ≠ r₂ → ∃ u, ι₁ (ιv u) = y := by
    intro y h₁ h₂ h₃ h₄
    obtain ⟨z, rfl⟩ := (hmem₁ y).2 ⟨h₁, h₂⟩
    obtain ⟨u, hu⟩ := hV.exists_eq (y := z) (fun e => h₃ (by rw [e, hdv]))
      (fun e => h₄ (by rw [e, hv₁]))
    exact ⟨u, congrArg ι₁ hu⟩
  obtain ⟨xe, hxe⟩ := hmem (y := s₃)
    (fun e => hax.symm (by simpa [s₃₁, hdT] using congrArg (·.1.2) e))
    (fun e => hab (by simpa [s₃₁, r₁₁] using (congrArg (·.1.1) e).symm))
    (fun e => hbx (by simpa [s₃₁, q₁₁] using congrArg (·.1.1) e))
    (fun e => hbx (by simpa [s₃₁, r₂₁] using congrArg (·.1.1) e))
  have hxe' : ι₁ (ιv (M₁.flip xe)) = q₃ := by
    rw [hV.flip_apply_flip xe (hE₁.injective (hxe.trans hv₀.symm)), hvflip]
  -- the last move
  have hlift : ∀ y : K'.Dart, ∃ u, φ y.1.1 = (ι₁ (ιv u)).1.1 ∧ φ y.1.2 = (ι₁ (ιv u)).1.2 := by
    intro y
    have hK : ({φ y.1.1, φ y.1.2} : Finset (Fin n)) ∈ K.faces := by
      rcases h.mem_or_subset y.2.2 with ⟨hK, -⟩ | ⟨hA, -⟩
      · simpa [Finset.image_insert] using hK
      · have := (Finset.card_le_card hA).trans (Finset.card_image_le.trans Finset.card_le_two)
        rw [Finset.card_eq_three.2 ⟨a, b, c, hab, hac, hbc, rfl⟩] at this
        omega
    let z : K.Dart := ⟨(φ y.1.1, φ y.1.2), h.strictMono.injective.ne y.2.1, hK⟩
    have hz : ∀ {w : K.Dart}, w.1.1 = x ∨ w.1.2 = x → z ≠ w := fun hw e => by
      subst e
      rcases hw with e | e <;> exact hxr ⟨_, e⟩
    obtain ⟨u, hu⟩ := hmem (hz (w := dT) (Or.inl (congrArg Prod.fst hdT)))
      (hz (w := r₁) (Or.inr (congrArg Prod.snd r₁₁)))
      (hz (w := q₁) (Or.inl (congrArg Prod.fst q₁₁)))
      (hz (w := r₂) (Or.inl (congrArg Prod.fst r₂₁)))
    exact ⟨u, by rw [hu], by rw [hu]⟩
  choose ιe hιe using hlift
  have hout : ∀ {y : K'.Dart} {u : D₁}, φ y.1.1 = (ι₁ (ιv u)).1.1 →
      φ y.1.2 = (ι₁ (ιv u)).1.2 → ιe y = u := fun {y u} e₁ e₂ =>
    hpinj (Subtype.ext (Prod.ext ((hιe y).1.symm.trans e₁) ((hιe y).2.symm.trans e₂)))
  have hE : M₁.IsEdgeErasure S'.toMap ιe xe := by
    refine ⟨fun e => hbc ?_, fun e => ?_, fun y y' e => ?_, ?_, fun y => ?_, fun y => ?_⟩
    · rw [hV.vert_eq_iff, hE₁.vert_eq_iff, hxe, hxe'] at e
      simpa [s₃₁, q₃₁] using (show s₃.1.1 = q₃.1.1 from e)
    · rw [hV.face_eq_iff, ← hE₁.faceMap_face, ← hE₁.faceMap_face, hxe, hxe',
        hE₁.faceMap_eq_iff] at e
      rcases e with e | ⟨-, e | e⟩
      exacts [hca (Sum.inl.inj (hfs₃.symm.trans (e.trans hfq₃))),
        hca (Sum.inl.inj (htc.symm.trans (e.symm.trans hfq₃))),
        hda (Sum.inl.inj (hfq₃.symm.trans (e.trans htd₁)))]
    · exact he' ((hιe y).1.trans (e ▸ (hιe y').1.symm)) ((hιe y).2.trans (e ▸ (hιe y').2.symm))
    · ext u
      simp only [Set.mem_range, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨y, rfl⟩ (e | e)
        · exact hxr ⟨y.1.2, by rw [(hιe y).2, e, hxe, s₃₁]⟩
        · exact hxr ⟨y.1.2, by rw [(hιe y).2, e, hxe', q₃₁]⟩
      · intro hu
        rw [not_or] at hu
        have hne : (ι₁ (ιv u)).1.1 ≠ x ∧ (ι₁ (ιv u)).1.2 ≠ x := by
          rw [← not_or]
          intro hx
          rcases hsix _ hx with e | e | e | e | e | e
          exacts [((hmem₁ _).1 ⟨_, e⟩).1 rfl, ((hmem₁ _).1 ⟨_, e⟩).2 rfl,
            hV.ne_left u (hE₁.injective (e.trans hdv.symm)),
            hu.1 (hpinj (e.trans hxe.symm)),
            hV.ne_right u (hE₁.injective (e.trans hv₁.symm)),
            hu.2 (hpinj (e.trans hxe'.symm))]
        obtain ⟨p, hp⟩ := h.merge_mem_range hne.1
        obtain ⟨q, hq⟩ := h.merge_mem_range hne.2
        have himg : ({p, q} : Finset (Fin n')).image φ =
            {(ι₁ (ιv u)).1.1, (ι₁ (ιv u)).1.2} := by simp [hp, hq]
        exact ⟨⟨(p, q), fun e => (ι₁ (ιv u)).2.1 (by rw [← hp, ← hq]; exact congrArg φ e),
          (h.faces_iff _).2 (Or.inl ⟨himg ▸ (ι₁ (ιv u)).2.2, by
            rw [himg]; simp [Ne.symm hne.1, Ne.symm hne.2]⟩)⟩, hout hp hq⟩
    · have hx₁ : ∀ {z : D₁}, ι₁ (ιv (ιe y)) = ι₁ (ιv z) → (ι₁ (ιv z)).1.2 = x → False :=
        fun e e' => hxr ⟨y.1.2, by rw [(hιe y).2, e, e']⟩
      have hf₀ : ιv (M₁.flip (ιe y)) = M₀.flip (ιv (ιe y)) := hV.flip_apply _
        (fun e => hx₁ (z := xe) (by rw [hxe, e, hv₀]) (by rw [hxe, s₃₁]))
        (fun e => hx₁ (z := M₁.flip xe) (by rw [hxe', e, hvflip]) (by rw [hxe', q₃₁]))
      refine hout ?_ ?_ <;> rw [hf₀, hE₁.flip_apply]
      exacts [(hιe y).2, (hιe y).1]
    · obtain ⟨w, hw⟩ := N.surjective (ι₁ (ιv (ιe y)))
      have hy : ∀ {z : K.Dart}, ι₁ (ιv (ιe y)) = z → z.1.1 ≠ x ∧ z.1.2 ≠ x := fun e =>
        ⟨fun e' => hxr ⟨y.1.1, by rw [(hιe y).1, e, e']⟩,
          fun e' => hxr ⟨y.1.2, by rw [(hιe y).2, e, e']⟩⟩
      have hy' : ∀ {z : K'.Dart}, φ z.1.1 = (N w).1.1 → φ z.1.2 = (N w).1.2 → y = z :=
        fun e₁ e₂ => he' ((hιe y).1.trans (hw ▸ e₁.symm)) ((hιe y).2.trans (hw ▸ e₂.symm))
      by_cases hcase : ∃ t, S.face w = Sum.inl t ∧ x ∈ triangleVertices t
      · obtain ⟨t, ht, htx⟩ := hcase
        have hmemw : w ∈ walk S.toMap dT ∨ w ∈ walk S.toMap r₁ ∨ w ∈ walk S.toMap q₁ := by
          rcases hxface ht htx with rfl | rfl | rfl
          exacts [Or.inl ((mem_walk_iff _ _ _).2 (ht.trans htc.symm)),
            Or.inr (Or.inl ((mem_walk_iff _ _ _).2 (ht.trans htd₁.symm))),
            Or.inr (Or.inr ((mem_walk_iff _ _ _).2 (ht.trans hta₁.symm)))]
        rw [(triangle_cycle S htc).1, (triangle_cycle S htd₁).1, (triangle_cycle S hta₁).1]
          at hmemw
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmemw
        rcases hmemw with (e | e | e) | (e | e | e) | (e | e | e) <;> rw [e] at hw hy'
        · -- after `xa`
          have hy₁ : y = u₁ := hy' (hpa.trans (congrArg Prod.fst s₂₁).symm)
            (hpb.trans (congrArg Prod.snd s₂₁).symm)
          have h1 := hrotv (u := ιe y) (z := Dart.flip K r₃)
            (hne₁ (p := a) (q := c) (by rw [hflip, r₃₁]) (by simp [hax]) (by simp [hcx]))
            (Or.inr ⟨by rw [← hw, hrot]; exact fun h' => ((hmem₁ _).1 h').2 rfl,
              by rw [← hw, hrot, show Dart.flip K dT = N r₃ from hr₃.symm, hrot]⟩)
          refine ⟨0, ?_, fun m hm => absurd hm (Nat.not_lt_zero m)⟩
          show ιe (S'.rot y) = M₁.rot (ιe y)
          refine hout ?_ ?_ <;>
            rw [h1, hy₁, show u₁ = N' u₃ from hu₃.symm, hrot', hflip, hflip', r₃₁, u₃₁]
          exacts [hpa, hpc]
        · exact absurd (congrArg Prod.snd s₃₁) (hy hw.symm).2
        · exact absurd (congrArg Prod.fst hdT) (hy (hw.symm.trans hs₃)).1
        · exact absurd (congrArg Prod.fst r₂₁) (hy hw.symm).1
        · -- after `xc`
          have hy₃ : y = u₃ := hy' (by rw [u₃₁]; exact hpc.trans (congrArg Prod.fst r₃₁).symm)
            (by rw [u₃₁]; exact hpa.trans (congrArg Prod.snd r₃₁).symm)
          have hq : Dart.flip K r₂ = q₃ := Subtype.ext (by rw [hflip, r₂₁, q₃₁])
          have h1 : M₁.rot (ιe y) = M₁.flip xe := hpinj (by
            show ι₁ (ιv (M₁.rot (ιe y))) = ι₁ (ιv (M₁.flip xe))
            rw [hxe']
            exact hrotv ⟨_, hvflip⟩ (Or.inl (by rw [← hw, hrot, hq])))
          have h2 := hrotv (u := M₁.flip xe) (z := Dart.flip K q₂)
            (hne₁ (p := c) (q := b) (by rw [hflip, q₂₁]) (by simp [hcx]) (by simp [hac.symm]))
            (Or.inl (by rw [hxe', hrot]))
          refine ⟨1, ?_, fun m hm => ?_⟩
          · show ιe (S'.rot y) = M₁.rot (M₁.rot (ιe y))
            refine hout ?_ ?_ <;> rw [h1, h2, hy₃, hrot', hflip, hflip', q₂₁, u₂₁]
            exacts [hpc, hpb]
          · obtain rfl : m = 0 := by omega
            exact Or.inr h1
        · exact absurd (congrArg Prod.snd r₁₁) (hy (hw.symm.trans hr₃)).2
        · -- after `xb`
          have hy₂ : y = u₂ := hy' (by rw [u₂₁]; exact hpb.trans (congrArg Prod.fst q₂₁).symm)
            (by rw [u₂₁]; exact hpc.trans (congrArg Prod.snd q₂₁).symm)
          have h1 : M₁.rot (ιe y) = xe := hpinj (by
            show ι₁ (ιv (M₁.rot (ιe y))) = ι₁ (ιv xe)
            rw [hxe]
            exact hrotv ⟨_, hv₀⟩ (Or.inl (by rw [← hw, hrot]; exact Dart.swap_swap s₃)))
          have h2 := hrotv (u := xe) (z := Dart.flip K s₂)
            (hne₁ (p := b) (q := a) (by rw [hflip, s₂₁]) (by simp [hbx]) (by simp [hab.symm]))
            (Or.inl (by rw [hxe, hrot]))
          refine ⟨1, ?_, fun m hm => ?_⟩
          · show ιe (S'.rot y) = M₁.rot (M₁.rot (ιe y))
            refine hout ?_ ?_ <;> rw [h1, h2, hy₂, hrot', hflip, hflip', s₂₁]
            exacts [hpb, hpa]
          · obtain rfl : m = 0 := by omega
            exact Or.inl h1
        · exact absurd (congrArg Prod.snd q₃₁) (hy hw.symm).2
        · exact absurd (congrArg Prod.fst q₁₁) (hy (hw.symm.trans hq₃)).1
      · -- a dart away from the three triangles
        push Not at hcase
        have hne : w.1.1 ≠ x ∧ w.1.2 ≠ x := by
          rw [← not_or]
          intro hx
          rcases hsixface w hx with e | e | e
          exacts [hcase tc e (by rw [hc]; simp), hcase td e (by rw [htd]; simp),
            hcase ta e (by rw [hta]; simp)]
        obtain ⟨p, hp⟩ := h.merge_mem_range hne.1
        obtain ⟨q, hq⟩ := h.merge_mem_range hne.2
        have himg : ({p, q} : Finset (Fin n')).image φ = {w.1.1, w.1.2} := by simp [hp, hq]
        let w' : K'.Dart := ⟨(p, q), fun e => w.2.1 (by rw [← hp, ← hq]; exact congrArg φ e),
          (h.faces_iff _).2 (Or.inl ⟨himg ▸ w.2.2, by
            rw [himg]; simp [Ne.symm hne.1, Ne.symm hne.2]⟩)⟩
        obtain ⟨n₁, n₂⟩ := next_eq_of_renamed h.strictMono hdisc (y := w) (y' := w') hp hq
          fun t ht => exists_merged_triangle h hpos (hcase t ht)
        have hyw : y = N' w' := hy' n₁ n₂
        have h1 := hrotv (u := ιe y) (z := Dart.flip K w)
          ((hmem₁ _).2 ⟨fun e => hne.2 (by simpa [hflip, hdT] using congrArg (·.1.1) e),
            fun e => hne.1 (by simpa [hflip, r₁₁] using congrArg (·.1.2) e)⟩)
          (Or.inl (by rw [← hw, hrot]))
        refine ⟨0, ?_, fun m hm => absurd hm (Nat.not_lt_zero m)⟩
        show ιe (S'.rot y) = M₁.rot (ιe y)
        refine hout ?_ ?_ <;> rw [h1, hyw, hrot', hflip, hflip']
        exacts [hq, hp]
  -- the discs
  have hdisc₁ : ∀ j : ι, ∃ y, ι₁ y = S.base.1 (Sum.inr j) := fun j =>
    (hmem₁ _).2
      ⟨fun e => Sum.inr_ne_inl ((S.base.2 (Sum.inr j)).symm.trans (e ▸ htc)),
        fun e => Sum.inr_ne_inl ((S.base.2 (Sum.inr j)).symm.trans (e ▸ htd₁))⟩
  choose xd hxd using hdisc₁
  have hface : ∀ j, hE₁.faceMap (Sum.inr j) = M₀.face (xd j) := fun j => by
    rw [← hE₁.faceMap_face, hxd]; exact congrArg _ (S.base.2 _).symm
  have hinl : ∀ t j, hE₁.faceMap (Sum.inl t) ≠ hE₁.faceMap (Sum.inr j) := fun t j e => by
    rcases (hE₁.faceMap_eq_iff _ _).1 e with e | ⟨-, e | e⟩
    exacts [Sum.inl_ne_inr e, Sum.inr_ne_inl (e.trans htc), Sum.inr_ne_inl (e.trans htd₁)]
  have hinr : ∀ j j', hE₁.faceMap (Sum.inr j) = hE₁.faceMap (Sum.inr j') → j = j' := by
    intro j j' e
    rcases (hE₁.faceMap_eq_iff _ _).1 e with e | ⟨-, e | e⟩
    exacts [Sum.inr.inj e, absurd (e.trans htc) Sum.inr_ne_inl,
      absurd (e.trans htd₁) Sum.inr_ne_inl]
  let base : F₀ → D₀ := fun f =>
    if hj : ∃ j, hE₁.faceMap (Sum.inr j) = f then xd hj.choose else surjInv M₀.face_surjective f
  have hbase : ∀ f, M₀.face (base f) = f := fun f => by
    by_cases hj : ∃ j, hE₁.faceMap (Sum.inr j) = f
    · simp only [base, dif_pos hj]
      exact (hface _).symm.trans hj.choose_spec
    · simp only [base, dif_neg hj]
      exact surjInv_eq _ _
  have hcol : ∀ {α : Type u} (Y : ι → α), ∃ Y₀ : F₀ → Option α,
      (∀ f, Sum.elim (fun _ => none) (fun j => some (Y j)) f = Y₀ (hE₁.faceMap f)) ∧
        Y₀ (hE₁.faceMap (S.toMap.face dT)) = none := by
    intro α Y
    refine ⟨fun f => if hj : ∃ j, hE₁.faceMap (Sum.inr j) = f then some (Y hj.choose) else none,
      ?_, ?_⟩
    · rintro (t | j) <;> dsimp only
      · rw [dif_neg fun ⟨j, hj⟩ => hinl t j hj.symm]; rfl
      · rw [dif_pos ⟨j, rfl⟩]
        exact congrArg (fun i => some (Y i)) (hinr _ _ (Exists.choose_spec
          (⟨j, rfl⟩ : ∃ j', hE₁.faceMap (Sum.inr j') = hE₁.faceMap (Sum.inr j)))).symm
    · dsimp only
      rw [show S.toMap.face dT = _ from htc, dif_neg fun ⟨j, hj⟩ => hinl tc j hj.symm]
  refine ⟨D₀, V₀, E₀, F₀, hfin, M₀, restrictOrientation hE₁ S.orientation, ι₁,
    ⟨splitFirstSide hE₁ base, face_splitFirstSide hE₁ hbase⟩,
    ⟨mergedFirstSide hE₁ base, face_mergedFirstSide hE₁ hbase⟩,
    eraseCompatible_split_merged hE₁ hbase S.orientation,
    D₁, V₁, E₁, F₁, hfin₁, M₁, ιv, dv, ιe, xe, ⟨hV, hE⟩, ⟨s₂₁, r₂₁⟩,
    ⟨hxe ▸ s₃₁, hxe' ▸ q₃₁⟩, hιe, fun j => ?_, fun {α} Y => hcol Y⟩
  show _ = splitFirstSide hE₁ base (Sum.inr j)
  have h₁ : (Sum.inr j : K.OrdTriangle ⊕ ι) ≠ S.toMap.face dT := fun e =>
    Sum.inr_ne_inl (e.trans htc)
  have h₂ : (Sum.inr j : K.OrdTriangle ⊕ ι) ≠ S.toMap.face (S.toMap.flip dT) := fun e =>
    Sum.inr_ne_inl (e.trans htd₁)
  have hj : ∃ j', hE₁.faceMap (Sum.inr j') = hE₁.faceMap (Sum.inr j) := ⟨j, rfl⟩
  rw [splitFirstSide, if_neg h₁, if_neg h₂]
  simp only [base, dif_pos hj]
  rw [hinr _ _ hj.choose_spec, hxd]

end IsBistellar

end ShortProofs.TuraevViroExtended
