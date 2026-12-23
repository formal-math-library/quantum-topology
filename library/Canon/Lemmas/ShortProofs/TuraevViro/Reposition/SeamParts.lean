/-
The pants and cylinders of a seamed surface as parts with bands.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Reposition.SeamTurns

/-!
# Parts with bands at a seam

The spine of a whole meets a part in the spine of a band of the part without the seam circles.
Its darts with triangles to the left are then the sides of the band off these circles.  An arc
that ends at a seam circle, the arc of a cylinder that starts at one and the two arcs of a pair
of pants that start at one turn there to and from the upright edge.

## Main results

* `IsBandIn.kept_part`: the sides in the whole.
* `IsBandIn.arc_end`, `IsBandIn.arc_start`, `IsBandIn.arcs_start`: **the turns at the seams.**
-/

universe v u

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory StringNet Function PreAbstractSimplicialComplex

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {n n₁ : ℕ} {ι ι₁ : Type} {K : PreAbstractSimplicialComplex (Fin n)}
  {P : Set (Fin 3 → Fin n)} {v : ι → Fin n} {K₁ : PreAbstractSimplicialComplex (Fin n₁)}
  {P₁ : Set (Fin 3 → Fin n₁)} {v₁ : ι₁ → Fin n₁}
  {S : _root_.TuraevViro.DiscClosure K P v} {S₁ : _root_.TuraevViro.DiscClosure K₁ P₁ v₁}
  {i : Fin n₁ → Fin n} {Γ : Set K.OrdEdge} {Γ₁ : Set K₁.OrdEdge} (f : IsTurnPart S S₁ i)
  {Rm κ : Type} {Sh : BandShape C Rm κ} {Y₁ : ι₁ → Center C} {j : Rm → K₁.Dart} {σ : κ → ι₁}
  {pair : Rm → Rm} {b₀ : Rm} {T : TreeShape} {arcs segs : List (List Rm)} {cs : List κ}
  {seam : κ → Prop}
  (h : IsBandIn Sh S₁.toMap S₁.orientation S₁.base (S₁.colours Y₁) Γ₁ j
    fun c => Sum.inr (σ c))
  (hΓ : ∀ z, S.toMap.edge (f.dart z) ∈ Γ ↔ S₁.toMap.edge z ∈ Γ₁ ∧ ¬∃ c, seam c ∧
    (S₁.toMap.face z = Sum.inr (σ c) ∨ S₁.toMap.face (S₁.toMap.flip z) = Sum.inr (σ c)))

include h

/-- Across a side along a circle is its disc. -/
theorem IsBandIn.face_flip_circle {c : κ} {b : Rm} (hb : b ∈ Sh.side c) :
    S₁.toMap.face (S₁.toMap.flip (j b)) = Sum.inr (σ c) := by
  have hd : S₁.toMap.flip (j b) ∈ walk S₁.toMap (S₁.base.1 (Sum.inr (σ c))) := by
    rw [← h.side_eq]
    exact List.mem_map_of_mem hb
  exact ((mem_walk_iff S₁.toMap _ _).1 hd).trans (S₁.base.2 _)

/-- A side across which is a disc lies along its circle. -/
theorem IsBandIn.mem_circle {c : κ} {b : Rm}
    (hb : S₁.toMap.face (S₁.toMap.flip (j b)) = Sum.inr (σ c)) : b ∈ Sh.side c := by
  have hd : S₁.toMap.flip (j b) ∈ walk S₁.toMap (S₁.base.1 (Sum.inr (σ c))) := by
    rw [mem_walk_iff, S₁.base.2]
    exact hb
  rw [← h.side_eq] at hd
  obtain ⟨b', hb', e⟩ := List.mem_map.1 hd
  exact h.cutRim.injective (S₁.toMap.flip.injective e) ▸ hb'

include hΓ

/-- **The sides of the part in the whole**: the darts of the spine with triangles to the left are
the sides off the seam circles. -/
theorem IsBandIn.kept_part
    (hown : ∀ c, ¬seam c → ∀ z, S₁.toMap.face z = Sum.inr (σ c) → ∀ w,
      ({i z.1.1, i z.1.2, w} : Finset (Fin n)) ∈ K.faces → w ∈ Set.range i) (z : K₁.Dart) :
    ((∃ t, S.toMap.face (f.dart z) = Sum.inl t) ∧ S.toMap.edge (f.dart z) ∈ Γ) ↔
      ∃ b, (∀ c, seam c → b ∉ Sh.side c) ∧ j b = z := by
  constructor
  · rintro ⟨⟨t, ht⟩, hz⟩
    obtain ⟨hzΓ, hns⟩ := (hΓ z).1 hz
    rcases hf : S₁.toMap.face z with t₁ | c'
    · obtain ⟨b, rfl⟩ := h.cutRim.mem_range.2 ⟨by
        rw [hf]; rfl, hzΓ⟩
      exact ⟨b, fun c hc hb => hns ⟨c, hc, Or.inr (h.face_flip_circle hb)⟩, rfl⟩
    · obtain ⟨c, hc⟩ := h.exists_disc (Sum.inr c')
        (by simp [_root_.TuraevViro.DiscClosure.colours])
      obtain rfl : σ c = c' := Sum.inr_injective hc
      by_cases hs : seam c
      · exact absurd ⟨c, hs, Or.inl hf⟩ hns
      · obtain ⟨c', hc'⟩ := f.exists_disc hf (hown c hs z hf)
        simp [ht] at hc'
  · rintro ⟨b, hb, rfl⟩
    obtain ⟨t, ht⟩ := h.exists_triangle_left b
    refine ⟨f.face_dart ht, (hΓ _).2 ⟨h.cutRim.edge_rim b, ?_⟩⟩
    rintro ⟨c, hc, e | e⟩
    · simp [ht] at e
    · exact hb c hc (h.mem_circle e)

variable [Finite Rm] (hrim : IsSubdividedRim Sh pair b₀ T arcs cs segs)
  (hp : ∀ b, pair b ≠ b → S₁.toMap.flip (j b) = j (pair b)) {u : K.Dart}
  (hne : u.1.2 ∉ Set.range i)
  (honly : ∀ d, S.toMap.edge d ∈ Γ → d.1.1 = u.1.1 → d = u ∨ d ∈ Set.range f.dart)

include hrim hp hne honly

/-- **An arc that ends at a seam circle** and the upright edge. -/
theorem IsBandIn.arc_end {L R : List (List Rm)} {X CX : List Rm} {c : κ} (hX : X ∈ arcs)
    (hC : Sh.side c = CX.reverse) (hc : seam c)
    (he : segs = L ++ X :: CX :: (X.map pair).reverse :: R) (hX0 : X ≠ []) (hC0 : CX ≠ [])
    (hu : u.1.1 = i (j (X.getLast hX0)).1.2) :
    IsNextIn S.toMap Γ u (S.toMap.flip (f.dart (j (X.getLast hX0)))) ∧
      IsNextIn S.toMap Γ (S.toMap.flip (f.dart (j (X.getLast hX0)))) u := by
  have hb0 : (X.map pair).reverse ≠ [] := by simp [hX0]
  have hhead : j ((X.map pair).reverse.head hb0) = S₁.toMap.flip (j (X.getLast hX0)) := by
    rw [List.head_reverse, List.getLast_map]
    refine (hp _ fun e => ?_).symm
    exact hrim.notMem_map_pair (List.mem_append_left _ hX) (List.getLast_mem hX0)
      (List.mem_map.2 ⟨_, List.mem_flatten.2 ⟨X, hX, List.getLast_mem hX0⟩, e⟩)
  have h₁ := h.isNextIn_segs hrim he hX0 hC0
  have h₂ := h.isNextIn_segs hrim (P := L ++ [X]) (A := CX) (A' := (X.map pair).reverse) (Q := R)
    (by simp [he]) hC0 hb0
  rw [hhead] at h₂
  have hmem : ∀ b ∈ CX, S.toMap.edge (f.dart (j b)) ∉ Γ ∧
      S.toMap.edge (f.dart (S₁.toMap.flip (j b))) ∉ Γ := fun b hb => by
    have hbc := h.face_flip_circle (c := c) (b := b) (by rw [hC]; simpa using hb)
    exact ⟨fun e => ((hΓ _).1 e).2 ⟨c, hc, Or.inr hbc⟩,
      fun e => ((hΓ _).1 e).2 ⟨c, hc, Or.inl hbc⟩⟩
  rw [f.flip_dart]
  exact f.seam_pair h₁ h₂ (h.isNextIn_circle hC hC0) (fun z hz => ((hΓ z).1 hz).1)
    (hmem _ (List.head_mem hC0)).1 (hmem _ (List.getLast_mem hC0)).2 hu hne honly

/-- **An arc that starts at the seam circle** with which the rim begins. -/
theorem IsBandIn.arc_start {R : List (List Rm)} {C₀ A B : List Rm} {c : κ} (hA : A ∈ arcs)
    (hC : Sh.side c = C₀.reverse) (hc : seam c) (he : segs = C₀ :: A :: R)
    (hB : segs.getLast? = some B) (hBA : B = (A.map pair).reverse) (hA0 : A ≠ []) (hC0 : C₀ ≠ [])
    (hu : u.1.1 = i (j (A.head hA0)).1.1) :
    IsNextIn S.toMap Γ u (f.dart (j (A.head hA0))) ∧
      IsNextIn S.toMap Γ (f.dart (j (A.head hA0))) u := by
  have hB0 : B ≠ [] := by simp [hBA, hA0]
  have h₁ := h.isNextIn_close hrim hB (A' := C₀) (by simp [he]) hB0 hC0
  have hlast : S₁.toMap.flip (j (B.getLast hB0)) = j (A.head hA0) := by
    simp only [hBA, List.getLast_reverse, List.head_map]
    rw [← hp _ fun e => ?_, S₁.toMap.flip_flip]
    exact hrim.notMem_map_pair (List.mem_append_left _ hA) (List.head_mem hA0)
      (List.mem_map.2 ⟨_, List.mem_flatten.2 ⟨A, hA, List.head_mem hA0⟩, e⟩)
  rw [hlast] at h₁
  have h₂ := h.isNextIn_segs hrim (P := []) (A := C₀) (A' := A) (Q := R) he hC0 hA0
  have hmem : ∀ b ∈ C₀, S.toMap.edge (f.dart (j b)) ∉ Γ ∧
      S.toMap.edge (f.dart (S₁.toMap.flip (j b))) ∉ Γ := fun b hb => by
    have hbc := h.face_flip_circle (c := c) (b := b) (by rw [hC]; simpa using hb)
    exact ⟨fun e => ((hΓ _).1 e).2 ⟨c, hc, Or.inr hbc⟩,
      fun e => ((hΓ _).1 e).2 ⟨c, hc, Or.inl hbc⟩⟩
  exact f.seam_pair h₁ h₂ (h.isNextIn_circle hC hC0) (fun z hz => ((hΓ z).1 hz).1)
    (hmem _ (List.head_mem hC0)).1 (hmem _ (List.getLast_mem hC0)).2 hu hne honly

/-- **The two arcs of pants that start at the seam circle** with which the rim ends. -/
theorem IsBandIn.arcs_start {A₁ A₂ CL CR CU : List Rm} {c : κ} (hA₁ : A₁ ∈ arcs)
    (hA₂ : A₂ ∈ arcs) (hC : Sh.side c = CU.reverse) (hc : seam c)
    (he : segs = [A₁, CL, (A₁.map pair).reverse, A₂, CR, (A₂.map pair).reverse, CU])
    (hs₁ : ∀ c', seam c' → ∀ b ∈ A₁ ++ A₂, b ∉ Sh.side c') (hA₁0 : A₁ ≠ [])
    (hA₂0 : A₂ ≠ []) (hC0 : CU ≠ []) (hu : u.1.1 = i (j (A₂.head hA₂0)).1.1)
    (huΓ : S.toMap.edge u ∈ Γ) :
    IsNextIn S.toMap Γ (f.dart (j (A₁.head hA₁0))) u ∧
      IsNextIn S.toMap Γ u (f.dart (j (A₂.head hA₂0))) := by
  have hnd : segs.flatten.Nodup := hrim.nodup_flatten
  have hback : ∀ {A : List Rm}, A ∈ arcs → ∀ (h0 : A ≠ []) (h0' : (A.map pair).reverse ≠ []),
      S₁.toMap.flip (j ((A.map pair).reverse.getLast h0')) = j (A.head h0) := fun {A} hA h0 _ => by
    simp only [List.getLast_reverse, List.head_map]
    rw [← hp _ fun e => ?_, S₁.toMap.flip_flip]
    exact hrim.notMem_map_pair (List.mem_append_left _ hA) (List.head_mem h0)
      (List.mem_map.2 ⟨_, List.mem_flatten.2 ⟨A, hA, List.head_mem h0⟩, e⟩)
  have h₁ := h.isNextIn_close hrim (A := CU) (A' := A₁) (by simp [he]) (by simp [he]) hC0 hA₁0
  have hb₁ : (A₁.map pair).reverse ≠ [] := by simp [hA₁0]
  have hb₂ : (A₂.map pair).reverse ≠ [] := by simp [hA₂0]
  have h₂ := h.isNextIn_segs hrim (P := [A₁, CL]) (A' := A₂)
    (Q := [CR, (A₂.map pair).reverse, CU]) (by simp [he]) hb₁ hA₂0
  rw [hback hA₁ hA₁0] at h₂
  have h₃ := h.isNextIn_segs hrim (P := [A₁, CL, (A₁.map pair).reverse, A₂, CR]) (A' := CU)
    (Q := []) (by simp [he]) hb₂ hC0
  rw [hback hA₂ hA₂0] at h₃
  have hmem : ∀ b ∈ CU, S.toMap.edge (f.dart (j b)) ∉ Γ ∧
      S.toMap.edge (f.dart (S₁.toMap.flip (j b))) ∉ Γ := fun b hb => by
    have hbc := h.face_flip_circle (c := c) (b := b) (by rw [hC]; simpa using hb)
    exact ⟨fun e => ((hΓ _).1 e).2 ⟨c, hc, Or.inr hbc⟩,
      fun e => ((hΓ _).1 e).2 ⟨c, hc, Or.inl hbc⟩⟩
  have hkept : ∀ b ∈ A₁ ++ A₂, S.toMap.edge (f.dart (j b)) ∈ Γ := fun b hb => by
    obtain ⟨t, ht⟩ := h.exists_triangle_left b
    refine (hΓ _).2 ⟨h.cutRim.edge_rim b, ?_⟩
    rintro ⟨c', hc', e | e⟩
    · simp [ht] at e
    · exact hs₁ c' hc' b hb (h.mem_circle e)
  have h12 : j (A₁.head hA₁0) ≠ j (A₂.head hA₂0) := fun e => by
    rw [he] at hnd
    simp only [List.flatten_cons, List.nodup_append] at hnd
    exact hnd.2.2 _ (List.head_mem hA₁0) _
      (by simp [List.head_mem hA₂0]) (h.cutRim.injective e)
  exact f.seam_triple h₁ h₂ h₃ (h.isNextIn_circle hC hC0) (h.exists_triangle_left _)
    (fun z c hz => h.edge_mem_disc hz) h12 (fun z hz => ((hΓ z).1 hz).1)
    (hkept _ (by simp [List.head_mem hA₁0])) (hkept _ (by simp [List.head_mem hA₂0]))
    (hmem _ (List.head_mem hC0)).1 (hmem _ (List.getLast_mem hC0)).2 hu hne huΓ honly

end ShortProofs.TuraevViroExtended
