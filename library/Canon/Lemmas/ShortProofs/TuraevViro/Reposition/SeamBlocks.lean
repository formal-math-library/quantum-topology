/-
The segments between two passages of a seam.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.PantsTree
import Canon.Lemmas.ShortProofs.TuraevViro.Reposition.SeamParts

/-!
# Blocks at a seam

An arc of a pair of pants to a seam circle goes on over the upright edge into the part beyond it,
which is a pair of pants or a cylinder, round it and back over the edge and the arc.  Along this
the spine of the whole turns from each side to the one before it.

## Main results

* `IsBandIn.isChain_pantsBlock`, `IsBandIn.isChain_axisBlock`: **the blocks.**
-/

universe v u

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory StringNet Function PreAbstractSimplicialComplex TreeShape

/-- Two segments follow each other by a relation. -/
theorem link_of_rel {α : Type*} {R : α → α → Prop} {A B : List α} (hA : A ≠ []) (hB : B ≠ [])
    (h : R (A.getLast hA) (B.head hB)) : ∀ x ∈ A.getLast?, ∀ y ∈ B.head?, R x y := by
  rintro x hx y hy
  rw [Option.mem_def, List.getLast?_eq_some_getLast hA, Option.some.injEq] at hx
  rw [Option.mem_def, List.head?_eq_some_head hB, Option.some.injEq] at hy
  exact hx ▸ hy ▸ h

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {n n₀ n₁ : ℕ} {ι ι₀ ι₁ : Type} {K : PreAbstractSimplicialComplex (Fin n)}
  {P : Set (Fin 3 → Fin n)} {v : ι → Fin n} {K₀ : PreAbstractSimplicialComplex (Fin n₀)}
  {P₀ : Set (Fin 3 → Fin n₀)} {v₀ : ι₀ → Fin n₀} {K₁ : PreAbstractSimplicialComplex (Fin n₁)}
  {P₁ : Set (Fin 3 → Fin n₁)} {v₁ : ι₁ → Fin n₁}
  {S : _root_.TuraevViro.DiscClosure K P v} {S₀ : _root_.TuraevViro.DiscClosure K₀ P₀ v₀}
  {S₁ : _root_.TuraevViro.DiscClosure K₁ P₁ v₁}
  {i₀ : Fin n₀ → Fin n} {i₁ : Fin n₁ → Fin n} {Γ : Set K.OrdEdge} {Γ₀ : Set K₀.OrdEdge}
  {Γ₁ : Set K₁.OrdEdge} (f₀ : IsTurnPart S S₀ i₀) (f₁ : IsTurnPart S S₁ i₁)

/-- An arc of a part back, among the darts of the whole. -/
theorem IsSubdividedRim.back_part {Rm κ : Type} {Sh : BandShape C Rm κ} {pair : Rm → Rm}
    {b : Rm} {T : TreeShape} {arcs segs : List (List Rm)} {cs : List κ}
    (hrim : IsSubdividedRim Sh pair b T arcs cs segs) {j : Rm → K₁.Dart}
    (hp : ∀ x, pair x ≠ x → S₁.toMap.flip (j x) = j (pair x)) {A : List Rm} (hA : A ∈ arcs) :
    ((A.map pair).reverse).map (f₁.dart ∘ j) =
      ((A.map (f₁.dart ∘ j)).map S.toMap.flip).reverse :=
  hrim.map_back (fun x hx => (f₁.flip_dart (j x)).trans (congrArg f₁.dart (hp x hx))) hA

variable {Rm₀ κ₀ Rm₁ κ₁ : Type} [Finite Rm₀] [Finite Rm₁] {Sh₀ : BandShape C Rm₀ κ₀}
  {Sh₁ : BandShape C Rm₁ κ₁} {Y₀ : ι₀ → Center C} {Y₁ : ι₁ → Center C} {j₀ : Rm₀ → K₀.Dart}
  {j₁ : Rm₁ → K₁.Dart} {σ₀ : κ₀ → ι₀} {σ₁ : κ₁ → ι₁} {pair₀ : Rm₀ → Rm₀} {pair₁ : Rm₁ → Rm₁}
  {b₀ : Rm₀} {b₁ : Rm₁} {T₀ : TreeShape} {arcs₀ segs₀ : List (List Rm₀)} {cs₀ : List κ₀}
  {seam₀ : κ₀ → Prop} {X CX : List Rm₀} {L R : List (List Rm₀)} {c₀ : κ₀}
  (h₀ : IsBandIn Sh₀ S₀.toMap S₀.orientation S₀.base (S₀.colours Y₀) Γ₀ j₀
    fun c => Sum.inr (σ₀ c))
  (hΓ₀ : ∀ z, S.toMap.edge (f₀.dart z) ∈ Γ ↔ S₀.toMap.edge z ∈ Γ₀ ∧ ¬∃ c, seam₀ c ∧
    (S₀.toMap.face z = Sum.inr (σ₀ c) ∨ S₀.toMap.face (S₀.toMap.flip z) = Sum.inr (σ₀ c)))
  (hrim₀ : IsSubdividedRim Sh₀ pair₀ b₀ T₀ arcs₀ cs₀ segs₀)
  (hp₀ : ∀ b, pair₀ b ≠ b → S₀.toMap.flip (j₀ b) = j₀ (pair₀ b))
  (hX : X ∈ arcs₀) (hC : Sh₀.side c₀ = CX.reverse) (hc₀ : seam₀ c₀)
  (he₀ : segs₀ = L ++ X :: CX :: (X.map pair₀).reverse :: R) (hX0 : X ≠ []) (hC0 : CX ≠ [])
  (h₁ : IsBandIn Sh₁ S₁.toMap S₁.orientation S₁.base (S₁.colours Y₁) Γ₁ j₁
    fun c => Sum.inr (σ₁ c))
  {u : K.Dart} (hu₀ : u.1.1 = i₀ (j₀ (X.getLast hX0)).1.2) (hdis : ∀ x y, i₀ x ≠ i₁ y)
  (honly₀ : ∀ d, S.toMap.edge d ∈ Γ → d.1.1 = u.1.1 → d = u ∨ d ∈ Set.range f₀.dart)
  (honly₁ : ∀ d, S.toMap.edge d ∈ Γ → d.1.1 = u.1.2 →
    d = S.toMap.flip u ∨ d ∈ Set.range f₁.dart)
  (hp₁ : ∀ b, pair₁ b ≠ b → S₁.toMap.flip (j₁ b) = j₁ (pair₁ b))

include h₀ hΓ₀ hrim₀ hp₀ hX hC hc₀ he₀ hC0 h₁ hu₀ hdis honly₀ honly₁ hp₁

/-- **Pants beyond the seam.** -/
theorem IsBandIn.isChain_pantsBlock {A₁ A₂ CL CR CU : List Rm₁} {cL cR cU : κ₁}
    (hrim₁ : IsPantsRim Sh₁ pair₁ b₁ A₁ A₂ CL CR CU cL cR cU)
    (hΓ₁ : ∀ z, S.toMap.edge (f₁.dart z) ∈ Γ ↔ S₁.toMap.edge z ∈ Γ₁ ∧ ¬∃ c, c = cU ∧
      (S₁.toMap.face z = Sum.inr (σ₁ c) ∨ S₁.toMap.face (S₁.toMap.flip z) = Sum.inr (σ₁ c)))
    (hA₁0 : A₁ ≠ []) (hu₁ : u.1.2 = i₁ (j₁ (A₁.head hA₁0)).1.1)
    (huΓ : S.toMap.edge u ∈ Γ) :
    let g₀ := f₀.dart ∘ j₀
    let g₁ := f₁.dart ∘ j₁
    let back := fun A : List K.Dart => (A.map S.toMap.flip).reverse
    ([X.map g₀ ++ [u], A₁.map g₁, CL.map g₁, back (A₁.map g₁), A₂.map g₁, CR.map g₁,
      back (A₂.map g₁), back (X.map g₀ ++ [u])].flatten).IsChain
        fun x y => IsNextIn S.toMap Γ y (S.toMap.flip x) := by
  intro g₀ g₁ back
  have hsub₀ : ∀ z, S.toMap.edge (f₀.dart z) ∈ Γ → S₀.toMap.edge z ∈ Γ₀ :=
    fun z hz => ((hΓ₀ z).1 hz).1
  have hsub₁ : ∀ z, S.toMap.edge (f₁.dart z) ∈ Γ → S₁.toMap.edge z ∈ Γ₁ :=
    fun z hz => ((hΓ₁ z).1 hz).1
  have hP := hrim₁.subdivided
  obtain ⟨hA₂0, hL0, hR0, hU0⟩ := hrim₁.ne_nil
  have hbA₁ : (A₁.map pair₁).reverse ≠ [] := by simp [hA₁0]
  have hbA₂ : (A₂.map pair₁).reverse ≠ [] := by simp [hA₂0]
  have hbX : (X.map pair₀).reverse ≠ [] := by simp [hX0]
  have hne₀ : u.1.2 ∉ Set.range i₀ := fun ⟨x, hx⟩ => hdis _ _ (hx.trans hu₁)
  have hne₁ : (S.toMap.flip u).1.2 ∉ Set.range i₁ := fun ⟨y, hy⟩ =>
    hdis _ _ (hu₀.symm.trans hy.symm)
  obtain ⟨hu₀a, hu₀b⟩ := h₀.arc_end f₀ hΓ₀ hrim₀ hp₀ hne₀ honly₀ hX hC hc₀ he₀ hX0 hC0 hu₀
  have hflipA : ∀ {A}, A ∈ [A₁, A₂] → ∀ (h0 : A ≠ []) (h0' : (A.map pair₁).reverse ≠ []),
      S₁.toMap.flip (j₁ ((A.map pair₁).reverse.getLast h0')) = j₁ (A.head h0) := by
    intro A hA h0 _
    simp only [List.getLast_reverse, List.head_map]
    rw [← hp₁ _ fun e => ?_, S₁.toMap.flip_flip]
    exact hP.notMem_map_pair (List.mem_append_left _ hA) (List.head_mem h0)
      (List.mem_map.2 ⟨_, List.mem_flatten.2 ⟨A, hA, List.head_mem h0⟩, e⟩)
  have hv₁₂ : (j₁ (A₂.head hA₂0)).1.1 = (j₁ (A₁.head hA₁0)).1.1 := by
    have e := (h₁.isNextIn_segs hP (P := [A₁, CL]) (A := (A₁.map pair₁).reverse) (A' := A₂)
      (Q := [CR, (A₂.map pair₁).reverse, CU]) rfl hbA₁ hA₂0).vert_eq
    rw [hflipA (by simp) hA₁0] at e
    exact e.symm
  have hUside : ∀ c', c' = cU → ∀ b ∈ A₁ ++ A₂, b ∉ Sh₁.side c' := fun c' hc' b hb hb' => by
    obtain ⟨A, hA, hbA⟩ : ∃ A ∈ [A₁, A₂], b ∈ A := by
      rcases List.mem_append.1 hb with hb | hb
      exacts [⟨_, by simp, hb⟩, ⟨_, by simp, hb⟩]
    exact hP.notMem_map_pair (List.mem_append_left _ hA) hbA
      (List.mem_map.2 ⟨b, List.mem_flatten.2 ⟨A, hA, hbA⟩, hP.pair_circle c' b hb'⟩)
  obtain ⟨hu₁a, hu₁b⟩ := h₁.arcs_start f₁ hΓ₁ hP hp₁ hne₁ honly₁
    (A₁ := A₁) (A₂ := A₂) (by simp) (by simp) hrim₁.side.2.2 rfl rfl hUside hA₁0 hA₂0 hU0
    (hu₁.trans (congrArg i₁ hv₁₂.symm)) (by rw [S.toMap.edge_flip_eq]; exact huΓ)
  -- the segments as sides of the parts
  have eX : back (X.map g₀ ++ [u]) = S.toMap.flip u :: (X.map pair₀).reverse.map g₀ := by
    rw [hrim₀.back_part f₀ hp₀ hX]
    simp [back, g₀]
  have eA₁ : back (A₁.map g₁) = (A₁.map pair₁).reverse.map g₁ :=
    (hP.back_part f₁ hp₁ (by simp)).symm
  have eA₂ : back (A₂.map g₁) = (A₂.map pair₁).reverse.map g₁ :=
    (hP.back_part f₁ hp₁ (by simp)).symm
  rw [eX, eA₁, eA₂]
  have hsegs₁ := fun A hA => h₁.turns_part f₁ hP hsub₁ (A := A) hA
  refine (List.isChain_flatten (by simp [hA₁0, hA₂0, hL0, hR0])).2 ⟨?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    refine ⟨?_, hsegs₁ A₁ (by simp), hsegs₁ CL (by simp), hsegs₁ _ (by simp), hsegs₁ A₂ (by simp),
      hsegs₁ CR (by simp), hsegs₁ _ (by simp), ?_⟩
    · refine List.isChain_append.2 ⟨h₀.turns_part f₀ hrim₀ hsub₀ (by simp [he₀]),
        List.isChain_singleton _, link_of_rel (by simp [hX0]) (by simp) ?_⟩
      rw [List.getLast_map, List.head_cons]
      exact hu₀a
    · refine List.isChain_cons.2 ⟨fun y hy => ?_,
        h₀.turns_part f₀ hrim₀ hsub₀ (A := (X.map pair₀).reverse) (by simp [he₀])⟩
      rw [Option.mem_def, List.head?_map, List.head?_eq_some_head hbX, Option.map_some,
        Option.some.injEq] at hy
      subst hy
      have e : j₀ ((X.map pair₀).reverse.head hbX) = S₀.toMap.flip (j₀ (X.getLast hX0)) := by
        rw [List.head_reverse, List.getLast_map]
        refine (hp₀ _ fun e => ?_).symm
        exact hrim₀.notMem_map_pair (List.mem_append_left _ hX) (List.getLast_mem hX0)
          (List.mem_map.2 ⟨_, List.mem_flatten.2 ⟨X, hX, List.getLast_mem hX0⟩, e⟩)
      show IsNextIn _ _ (f₀.dart _) (S.toMap.flip (S.toMap.flip u))
      rw [S.toMap.flip_flip, e, ← f₀.flip_dart]
      exact hu₀b
  · simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
    refine ⟨link_of_rel (by simp) (by simpa using hA₁0) ?_,
      link_of_rel (by simpa using hA₁0) (by simpa using hL0) ?_,
      link_of_rel (by simpa using hL0) (by simpa using hbA₁) ?_,
      link_of_rel (by simpa using hbA₁) (by simpa using hA₂0) ?_,
      link_of_rel (by simpa using hA₂0) (by simpa using hR0) ?_,
      link_of_rel (by simpa using hR0) (by simpa using hbA₂) ?_,
      link_of_rel (by simpa using hbA₂) (by simp) ?_⟩
    all_goals simp only [List.getLast_append_singleton, List.head_map, List.getLast_map,
      List.head_cons]
    · exact hu₁a
    · exact h₁.link_part f₁ hP hsub₁ (L := []) rfl hA₁0 hL0
    · exact h₁.link_part f₁ hP hsub₁ (L := [A₁]) (A := CL) (A' := (A₁.map pair₁).reverse)
        rfl hL0 hbA₁
    · exact h₁.link_part f₁ hP hsub₁ (L := [A₁, CL]) (A := (A₁.map pair₁).reverse)
        (A' := A₂) rfl hbA₁ hA₂0
    · exact h₁.link_part f₁ hP hsub₁ (L := [A₁, CL, (A₁.map pair₁).reverse]) rfl hA₂0 hR0
    · exact h₁.link_part f₁ hP hsub₁ (L := [A₁, CL, (A₁.map pair₁).reverse, A₂]) (A := CR)
        (A' := (A₂.map pair₁).reverse) rfl hR0 hbA₂
    · show IsNextIn _ _ (S.toMap.flip u) (S.toMap.flip (f₁.dart _))
      rw [f₁.flip_dart, hflipA (by simp) hA₂0]
      exact hu₁b

/-- **A cylinder beyond the seam.** -/
theorem IsBandIn.isChain_axisBlock {C₀ A C₁ : List Rm₁} {d₀ d₁ : κ₁}
    (hrim₁ : IsSubdividedRim Sh₁ pair₁ b₁ (leaf (spike (leaf nil) nil)) [A] [d₀, d₁]
      [C₀, A, C₁, (A.map pair₁).reverse])
    (hΓ₁ : ∀ z, S.toMap.edge (f₁.dart z) ∈ Γ ↔ S₁.toMap.edge z ∈ Γ₁ ∧ ¬∃ c, c = d₀ ∧
      (S₁.toMap.face z = Sum.inr (σ₁ c) ∨ S₁.toMap.face (S₁.toMap.flip z) = Sum.inr (σ₁ c)))
    (hA0 : A ≠ []) (hu₁ : u.1.2 = i₁ (j₁ (A.head hA0)).1.1) :
    let g₀ := f₀.dart ∘ j₀
    let g₁ := f₁.dart ∘ j₁
    let back := fun B : List K.Dart => (B.map S.toMap.flip).reverse
    ([X.map g₀ ++ u :: A.map g₁, C₁.map g₁, back (X.map g₀ ++ u :: A.map g₁)].flatten).IsChain
        fun x y => IsNextIn S.toMap Γ y (S.toMap.flip x) := by
  intro g₀ g₁ back
  have hsub₀ : ∀ z, S.toMap.edge (f₀.dart z) ∈ Γ → S₀.toMap.edge z ∈ Γ₀ :=
    fun z hz => ((hΓ₀ z).1 hz).1
  have hsub₁ : ∀ z, S.toMap.edge (f₁.dart z) ∈ Γ → S₁.toMap.edge z ∈ Γ₁ :=
    fun z hz => ((hΓ₁ z).1 hz).1
  have hC₀0 : C₀ ≠ [] := hrim₁.ne_nil C₀ (by simp)
  have hC₁0 : C₁ ≠ [] := hrim₁.ne_nil C₁ (by simp)
  have hside : Sh₁.side d₀ = C₀.reverse := by
    have hw := hrim₁.segWord
    rcases hw with _ | hr
    simp
  have hbA : (A.map pair₁).reverse ≠ [] := by simp [hA0]
  have hbX : (X.map pair₀).reverse ≠ [] := by simp [hX0]
  have hne₀ : u.1.2 ∉ Set.range i₀ := fun ⟨x, hx⟩ => hdis _ _ (hx.trans hu₁)
  have hne₁ : (S.toMap.flip u).1.2 ∉ Set.range i₁ := fun ⟨y, hy⟩ =>
    hdis _ _ (hu₀.symm.trans hy.symm)
  obtain ⟨hu₀a, hu₀b⟩ := h₀.arc_end f₀ hΓ₀ hrim₀ hp₀ hne₀ honly₀ hX hC hc₀ he₀ hX0 hC0 hu₀
  obtain ⟨hu₁a, hu₁b⟩ := h₁.arc_start f₁ hΓ₁ hrim₁ hp₁ hne₁ honly₁ (A := A) (by simp) hside rfl
    rfl rfl rfl hA0 hC₀0 hu₁
  have eS : back (X.map g₀ ++ u :: A.map g₁) =
      (A.map pair₁).reverse.map g₁ ++ S.toMap.flip u :: (X.map pair₀).reverse.map g₀ := by
    rw [hrim₀.back_part f₀ hp₀ hX, hrim₁.back_part f₁ hp₁ (A := A) (by simp)]
    simp [back, g₀, g₁]
  rw [eS]
  have hX' : j₀ ((X.map pair₀).reverse.head hbX) = S₀.toMap.flip (j₀ (X.getLast hX0)) := by
    rw [List.head_reverse, List.getLast_map]
    refine (hp₀ _ fun e => ?_).symm
    exact hrim₀.notMem_map_pair (List.mem_append_left _ hX) (List.getLast_mem hX0)
      (List.mem_map.2 ⟨_, List.mem_flatten.2 ⟨X, hX, List.getLast_mem hX0⟩, e⟩)
  have hA' : S₁.toMap.flip (j₁ ((A.map pair₁).reverse.getLast hbA)) = j₁ (A.head hA0) := by
    simp only [List.getLast_reverse, List.head_map]
    rw [← hp₁ _ fun e => ?_, S₁.toMap.flip_flip]
    exact hrim₁.notMem_map_pair (List.mem_append_left _ (by simp : A ∈ [A])) (List.head_mem hA0)
      (List.mem_map.2 ⟨_, List.mem_flatten.2 ⟨A, by simp, List.head_mem hA0⟩, e⟩)
  refine (List.isChain_flatten (by simp [hC₁0])).2 ⟨?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    refine ⟨?_, h₁.turns_part f₁ hrim₁ hsub₁ (A := C₁) (by simp), ?_⟩
    · refine List.isChain_append.2 ⟨h₀.turns_part f₀ hrim₀ hsub₀ (by simp [he₀]),
        List.isChain_cons.2 ⟨link_of_rel (R := fun _ y => IsNextIn S.toMap Γ y (S.toMap.flip u))
            (A := [u]) (by simp) (by simpa using hA0) ?_ u rfl,
          h₁.turns_part f₁ hrim₁ hsub₁ (A := A) (by simp)⟩,
        link_of_rel (by simp [hX0]) (by simp) ?_⟩
      · rw [List.head_map]
        exact hu₁b
      · rw [List.getLast_map, List.head_cons]
        exact hu₀a
    · refine List.isChain_append.2 ⟨h₁.turns_part f₁ hrim₁ hsub₁ (A := (A.map pair₁).reverse)
          (by simp), List.isChain_cons.2 ⟨fun y hy => ?_,
          h₀.turns_part f₀ hrim₀ hsub₀ (A := (X.map pair₀).reverse) (by simp [he₀])⟩,
        link_of_rel (by simpa using hbA) (by simp) ?_⟩
      · rw [Option.mem_def, List.head?_map, List.head?_eq_some_head hbX, Option.map_some,
          Option.some.injEq] at hy
        subst hy
        show IsNextIn _ _ (f₀.dart _) (S.toMap.flip (S.toMap.flip u))
        rw [S.toMap.flip_flip, hX', ← f₀.flip_dart]
        exact hu₀b
      · simp only [List.getLast_map, List.head_cons]
        show IsNextIn _ _ (S.toMap.flip u) (S.toMap.flip (f₁.dart _))
        rw [f₁.flip_dart, hA']
        exact hu₁a
  · simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
    refine ⟨link_of_rel (by simp) (by simpa using hC₁0) ?_,
      link_of_rel (by simpa using hC₁0) (by simp) ?_⟩
    · rw [List.getLast_append_of_ne_nil _ (by simp), List.getLast_cons (by simpa using hA0),
        List.getLast_map, List.head_map]
      exact h₁.link_part f₁ hrim₁ hsub₁ (L := [C₀]) rfl hA0 hC₁0
    · rw [List.getLast_map, List.head_append_of_ne_nil (by simpa using hbA), List.head_map]
      exact h₁.link_part f₁ hrim₁ hsub₁ (L := [C₀, A]) (A := C₁) (A' := (A.map pair₁).reverse)
        rfl hC₁0 hbA

end ShortProofs.TuraevViroExtended
