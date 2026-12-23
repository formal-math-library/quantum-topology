/-
The turns of bands of parts at the seams of a surface.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.PartTurns
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.TreeRims
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.SpineBand

/-!
# Turns at seams

A band of a part gives the turns of the spine of the whole along its segments.  At a point of a
seam circle of the part, where one arc of the part ends, the arc and the upright edge follow each
other, and where two arcs start, one turn gives those to and from the upright edge.  A circle of
the band with no further triangles on it in the whole is the boundary of a disc there.

## Main results

* `IsBandIn.isNextIn_circle`, `IsBandIn.isNextIn_close`: the turns at a circle and where the rim
  closes up.
* `IsBandIn.turns_part`, `IsBandIn.link_part`: the segments of the part in the whole.
* `IsTurnPart.seam_pair`, `IsTurnPart.seam_triple`: **the turns at the seam.**
* `IsBandIn.circle_part`: **the discs.**
-/

universe v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory StringNet Function PreAbstractSimplicialComplex

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

section Map

variable {Rm κ D V E F : Type t} [Finite D] {Sh : BandShape C Rm κ}
  {M : CombinatorialMapB D V E F} {o : Orientation M}
  {base : {b : F → D // ∀ f, M.face (b f) = f}} {Y : F → Option (Center C)} {Γ : Set E}
  {j : Rm → D} {disc : κ → F} {pair : Rm → Rm} {b₀ : Rm} {T : TreeShape}
  {arcs segs : List (List Rm)} {cs : List κ}

/-- The sides of a cell follow each other round it. -/
theorem isChain_walk (d : D) :
    (walk M d).IsChain (fun a b => (M.rot⁻¹ * M.flip) a = b) ∧
      ∀ a ∈ (walk M d).getLast?, (M.rot⁻¹ * M.flip) a = d := by
  have hper : d ∈ periodicPts (⇑(M.rot⁻¹ * M.flip)) :=
    ⟨orderOf (M.rot⁻¹ * M.flip), orderOf_pos _, by
      show (⇑(M.rot⁻¹ * M.flip))^[_] d = d
      rw [Equiv.Perm.iterate_eq_pow, pow_orderOf_eq_one]
      rfl⟩
  refine ⟨List.isChain_iff_getElem.2 fun m hm => ?_, fun a ha => ?_⟩
  · simp only [walk, List.getElem_iterate, iterate_succ_apply']
  · have hpos := minimalPeriod_pos_of_mem_periodicPts hper
    rw [Option.mem_def, List.getLast?_eq_getElem?, walk,
      List.getElem?_eq_getElem (by simp only [List.length_iterate]; omega),
      List.getElem_iterate, Option.some.injEq] at ha
    rw [← ha, ← iterate_succ_apply' (⇑(M.rot⁻¹ * M.flip)), List.length_iterate,
      Nat.succ_eq_add_one, Nat.sub_add_cancel hpos]
    exact iterate_minimalPeriod

/-- **A turn round a circle**: from its last side reversed to its first. -/
theorem IsBandIn.isNextIn_circle (h : IsBandIn Sh M o base Y Γ j disc) {c : κ} {A : List Rm}
    (hA : Sh.side c = A.reverse) (hne : A ≠ []) :
    IsNextIn M Γ (M.flip (j (A.getLast hne))) (j (A.head hne)) := by
  obtain ⟨-, hlast⟩ := isChain_walk (M := M) (base.1 (disc c))
  have hw : walk M (base.1 (disc c)) = (A.reverse).map fun b => M.flip (j b) :=
    hA ▸ (h.side_eq c).symm
  have hd : base.1 (disc c) = M.flip (j (A.getLast hne)) := by
    have e : (walk M (base.1 (disc c))).head? = some (base.1 (disc c)) := by
      rw [walk]
      obtain ⟨m, hm⟩ : ∃ m, minimalPeriod (⇑(M.rot⁻¹ * M.flip)) (base.1 (disc c)) = m + 1 := by
        refine ⟨_, (Nat.sub_add_cancel ?_).symm⟩
        by_contra h0
        rw [walk, show minimalPeriod (⇑(M.rot⁻¹ * M.flip)) (base.1 (disc c)) = 0 by omega] at hw
        exact hne (by simpa using hw.symm)
      rw [hm]
      rfl
    rw [hw, List.map_reverse, List.head?_reverse, List.getLast?_map,
      List.getLast?_eq_some_getLast hne] at e
    exact (Option.some.inj e).symm
  have e := hlast (M.flip (j (A.head hne))) (by
    rw [hw, List.map_reverse, List.getLast?_reverse, List.head?_map,
      List.head?_eq_some_head hne]
    rfl)
  rw [hd, Equiv.Perm.mul_apply, M.flip_flip, Equiv.Perm.inv_eq_iff_eq] at e
  exact ⟨0, e.symm, fun m hm => absurd hm (Nat.not_lt_zero m)⟩

variable [Finite Rm]

/-- Where the rim closes up the spine turns from the first segment back to the last. -/
theorem IsBandIn.isNextIn_close (h : IsBandIn Sh M o base Y Γ j disc)
    (hrim : IsSubdividedRim Sh pair b₀ T arcs cs segs) {A A' : List Rm}
    (hA : segs.getLast? = some A) (hA' : segs.head? = some A') (hne : A ≠ []) (hne' : A' ≠ []) :
    IsNextIn M Γ (j (A'.head hne')) (M.flip (j (A.getLast hne))) := by
  obtain ⟨-, hl⟩ := hrim.isChain_flatten
  obtain ⟨L, rfl⟩ := List.getLast?_eq_some_iff.1 hA
  have e := hl (A.getLast hne) (by simp [List.getLast?_append, List.getLast?_eq_some_getLast hne])
    (A'.head hne') (by
      obtain ⟨L', e⟩ := List.head?_eq_some_iff.1 hA'
      rw [e, List.flatten_cons, List.head?_append_of_ne_nil _ hne', List.head?_eq_some_head hne']
      rfl)
  rw [← e]
  exact h.isNextIn_next _

/-- Along a segment the spine turns from each side to the one before it. -/
theorem IsBandIn.isChain_seg (h : IsBandIn Sh M o base Y Γ j disc)
    (hrim : IsSubdividedRim Sh pair b₀ T arcs cs segs) {A : List Rm} (hA : A ∈ segs) :
    (A.map j).IsChain fun x y => IsNextIn M Γ y (M.flip x) := by
  obtain ⟨hc, -⟩ := hrim.isChain_flatten
  have hc' := ((List.isChain_flatten fun e => hrim.ne_nil _ e rfl).1 hc).1 A hA
  rw [List.isChain_map]
  refine hc'.imp fun a b e => ?_
  subst e
  exact h.isNextIn_next b

end Map

variable {n n₁ : ℕ} {ι ι₁ : Type} {K : PreAbstractSimplicialComplex (Fin n)}
  {P : Set (Fin 3 → Fin n)} {v : ι → Fin n} {K₁ : PreAbstractSimplicialComplex (Fin n₁)}
  {P₁ : Set (Fin 3 → Fin n₁)} {v₁ : ι₁ → Fin n₁}
  {S : _root_.TuraevViro.DiscClosure K P v} {S₁ : _root_.TuraevViro.DiscClosure K₁ P₁ v₁}
  {i : Fin n₁ → Fin n} {Γ : Set K.OrdEdge} {Γ₁ : Set K₁.OrdEdge}

namespace IsTurnPart

variable (f : IsTurnPart S S₁ i)

/-- **An arc ends at the seam**: with the upright edge `u` it makes the two spine darts there. -/
theorem seam_pair {a e w : K₁.Dart} (hea : IsNextIn S₁.toMap Γ₁ e a)
    (haw : IsNextIn S₁.toMap Γ₁ a w) (hwe : IsNextIn S₁.toMap Γ₁ w e)
    (hsub : ∀ z, S.toMap.edge (f.dart z) ∈ Γ → S₁.toMap.edge z ∈ Γ₁)
    (he : S.toMap.edge (f.dart e) ∉ Γ) (hw : S.toMap.edge (f.dart w) ∉ Γ) {u : K.Dart}
    (hu : u.1.1 = i a.1.1) (hne : u.1.2 ∉ Set.range i)
    (honly : ∀ d, S.toMap.edge d ∈ Γ → d.1.1 = u.1.1 → d = u ∨ d ∈ Set.range f.dart) :
    IsNextIn S.toMap Γ u (f.dart a) ∧ IsNextIn S.toMap Γ (f.dart a) u := by
  have key : ∀ z, z.1.1 = u.1.1 → S.toMap.edge z ∈ Γ → z = u ∨ z = f.dart a := by
    intro z hz hzΓ
    rcases honly z hzΓ hz with rfl | ⟨z, rfl⟩
    · exact Or.inl rfl
    · have := mem_of_closed_turns (M := S₁.toMap) (Γ := Γ₁) (Z := {e, a, w}) (x := a)
        (by simp) (by
          rintro x (rfl | rfl | rfl)
          exacts [⟨a, by simp, hea⟩, ⟨w, by simp, haw⟩, ⟨e, by simp, hwe⟩])
        (z := z) (f.strictMono.injective (hz.trans hu)) (hsub z hzΓ)
      rcases this with rfl | rfl | rfl
      exacts [absurd hzΓ he, Or.inr rfl, absurd hzΓ hw]
  have hua : u ≠ f.dart a := fun e => hne ⟨a.1.2, by rw [e]; rfl⟩
  exact ⟨IsNextIn.of_pair hu.symm hua key, IsNextIn.of_pair hu hua.symm
    fun z hz hzΓ => (key z (hz.trans hu.symm) hzΓ).symm⟩

/-- **Two arcs start at the seam**: the turn from `a₂` to `a₁` goes on to the upright edge `u`
and back to `a₂`. -/
theorem seam_triple {a₁ a₂ e w : K₁.Dart} (h₁ : IsNextIn S₁.toMap Γ₁ a₁ w)
    (h₂ : IsNextIn S₁.toMap Γ₁ a₂ a₁) (he₂ : IsNextIn S₁.toMap Γ₁ e a₂)
    (hwe : IsNextIn S₁.toMap Γ₁ w e) (htri : ∃ t, S₁.toMap.face a₂ = Sum.inl t)
    (hdisc : ∀ z c, S₁.toMap.face z = Sum.inr c → S₁.toMap.edge z ∈ Γ₁)
    (hne₁₂ : a₁ ≠ a₂) (hsub : ∀ z, S.toMap.edge (f.dart z) ∈ Γ → S₁.toMap.edge z ∈ Γ₁)
    (ha₁ : S.toMap.edge (f.dart a₁) ∈ Γ) (ha₂ : S.toMap.edge (f.dart a₂) ∈ Γ)
    (he : S.toMap.edge (f.dart e) ∉ Γ) (hw : S.toMap.edge (f.dart w) ∉ Γ) {u : K.Dart}
    (hu : u.1.1 = i a₂.1.1) (hne : u.1.2 ∉ Set.range i) (huΓ : S.toMap.edge u ∈ Γ)
    (honly : ∀ d, S.toMap.edge d ∈ Γ → d.1.1 = u.1.1 → d = u ∨ d ∈ Set.range f.dart) :
    IsNextIn S.toMap Γ (f.dart a₁) u ∧ IsNextIn S.toMap Γ u (f.dart a₂) := by
  have hnot : ∀ z, u ≠ f.dart z := fun z e => hne ⟨z.1.2, by rw [e]; rfl⟩
  refine IsNextIn.of_triple (f.isNextIn h₂ htri hdisc hsub) hu (hnot a₂) (hnot a₁)
    (f.dart_injective.ne hne₁₂.symm) ha₂ ha₁ huΓ fun z hz hzΓ => ?_
  rcases honly z hzΓ (hz.trans hu.symm) with rfl | ⟨z, rfl⟩
  · exact Or.inr (Or.inr rfl)
  · have := mem_of_closed_turns (M := S₁.toMap) (Γ := Γ₁) (Z := {a₁, a₂, e, w}) (x := a₂)
      (by simp) (by
        rintro x (rfl | rfl | rfl | rfl)
        exacts [⟨w, by simp, h₁⟩, ⟨a₁, by simp, h₂⟩, ⟨a₂, by simp, he₂⟩, ⟨e, by simp, hwe⟩])
      (z := z) (f.strictMono.injective hz) (hsub z hzΓ)
    rcases this with rfl | rfl | rfl | rfl
    exacts [Or.inr (Or.inl rfl), Or.inl rfl, absurd hzΓ he, absurd hzΓ hw]

end IsTurnPart

variable (f : IsTurnPart S S₁ i) {Rm κ : Type} {Sh : BandShape C Rm κ} {Y₁ : ι₁ → Center C}
  {j : Rm → K₁.Dart} {σ : κ → ι₁} {pair : Rm → Rm} {b₀ : Rm} {T : TreeShape}
  {arcs segs : List (List Rm)} {cs : List κ}

section Band

variable (h : IsBandIn Sh S₁.toMap S₁.orientation S₁.base (S₁.colours Y₁) Γ₁ j
  fun c => Sum.inr (σ c))

include h

/-- Left of a side of the band is a triangle. -/
theorem IsBandIn.exists_triangle_left (b : Rm) : ∃ t, S₁.toMap.face (j b) = Sum.inl t := by
  have := h.face_side b
  rcases hf : S₁.toMap.face (j b) with t | c
  · exact ⟨t, rfl⟩
  · rw [hf] at this
    simp [_root_.TuraevViro.DiscClosure.colours] at this

/-- The sides of the discs are edges of the spine. -/
theorem IsBandIn.edge_mem_disc {z : K₁.Dart} {c : ι₁} (hz : S₁.toMap.face z = Sum.inr c) :
    S₁.toMap.edge z ∈ Γ₁ := by
  obtain ⟨i', hi'⟩ := h.exists_disc (Sum.inr c) (by simp [_root_.TuraevViro.DiscClosure.colours])
  have hmem : z ∈ walk S₁.toMap (S₁.base.1 (Sum.inr (σ i'))) := by
    rw [mem_walk_iff, S₁.base.2, hz]
    exact hi'.symm
  rw [← h.side_eq] at hmem
  obtain ⟨b, -, rfl⟩ := List.mem_map.1 hmem
  exact (h.edge_mem b).2

variable [Finite Rm]

/-- **The turns along a segment, in the whole.** -/
theorem IsBandIn.turns_part (hrim : IsSubdividedRim Sh pair b₀ T arcs cs segs)
    (hsub : ∀ z, S.toMap.edge (f.dart z) ∈ Γ → S₁.toMap.edge z ∈ Γ₁) {A : List Rm}
    (hA : A ∈ segs) :
    (A.map (f.dart ∘ j)).IsChain fun x y => IsNextIn S.toMap Γ y (S.toMap.flip x) := by
  rw [← List.map_map]
  refine f.isChain_isNextIn (h.isChain_seg hrim hA) (fun x hx => ?_)
    (fun z c hz => h.edge_mem_disc hz) hsub
  obtain ⟨b, -, rfl⟩ := List.mem_map.1 hx
  exact h.exists_triangle_left b

/-- **The turn from a segment to the next, in the whole.** -/
theorem IsBandIn.link_part (hrim : IsSubdividedRim Sh pair b₀ T arcs cs segs)
    (hsub : ∀ z, S.toMap.edge (f.dart z) ∈ Γ → S₁.toMap.edge z ∈ Γ₁)
    {L R : List (List Rm)} {A A' : List Rm} (he : segs = L ++ A :: A' :: R) (hne : A ≠ [])
    (hne' : A' ≠ []) :
    IsNextIn S.toMap Γ (f.dart (j (A'.head hne')))
      (S.toMap.flip (f.dart (j (A.getLast hne)))) := by
  rw [f.flip_dart]
  exact f.isNextIn (h.isNextIn_segs hrim he hne hne') (h.exists_triangle_left _)
    (fun z c hz => h.edge_mem_disc hz) hsub

omit [Finite Rm] in
/-- **A circle of the band is the boundary of a disc of the whole**, when the triangles on it
come from the part and the marked vertices correspond. -/
theorem IsBandIn.circle_part {c : κ} {A : List Rm} (hA : Sh.side c = A.reverse) (hne : A ≠ [])
    (hown : ∀ z, S₁.toMap.face z = Sum.inr (σ c) → ∀ w,
      ({i z.1.1, i z.1.2, w} : Finset (Fin n)) ∈ K.faces → w ∈ Set.range i)
    {a : ι} (hv : v a = i (v₁ (σ c))) :
    walk S.toMap (S.base.1 (Sum.inr a)) =
      ((A.map (f.dart ∘ j)).map S.toMap.flip).reverse := by
  set L₁ := walk S₁.toMap (S₁.base.1 (Sum.inr (σ c)))
  have hL₁ : L₁ = (A.map fun b => S₁.toMap.flip (j b)).reverse := by
    rw [← List.map_reverse, ← hA]
    exact (h.side_eq c).symm
  have hL : ((A.map (f.dart ∘ j)).map S.toMap.flip).reverse = L₁.map f.dart := by
    rw [hL₁, List.map_reverse, List.map_map, List.map_map]
    exact congrArg List.reverse (List.map_congr_left fun b _ => f.flip_dart (j b))
  obtain ⟨hc, hl⟩ := isChain_walk (M := S₁.toMap) (S₁.base.1 (Sum.inr (σ c)))
  have hhead : L₁.head? = some (S₁.base.1 (Sum.inr (σ c))) := by
    have hne₁ : L₁ ≠ [] := by rw [hL₁]; simpa using hne
    obtain ⟨m, hm⟩ : ∃ m, minimalPeriod (⇑(S₁.toMap.rot⁻¹ * S₁.toMap.flip))
        (S₁.base.1 (Sum.inr (σ c))) = m + 1 := by
      refine ⟨_, (Nat.sub_add_cancel ?_).symm⟩
      by_contra h0
      refine hne₁ ?_
      show List.iterate _ _ _ = _
      rw [show minimalPeriod (⇑(S₁.toMap.rot⁻¹ * S₁.toMap.flip)) _ = 0 by omega]
      rfl
    show (List.iterate _ _ _).head? = _
    rw [hm]
    rfl
  have hnd : L₁.Nodup := nodup_walk _ _
  rw [hL]
  refine (walk_eq_of_discs (by rw [List.head?_map, hhead]; rfl) (hnd.map f.dart_injective)
    (fun d hd => ?_) ?_ (fun d hd => ?_) ?_).2
  · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hd
    have hzf : S₁.toMap.face z = Sum.inr (σ c) :=
      ((mem_walk_iff S₁.toMap _ _).1 hz).trans (S₁.base.2 _)
    exact f.exists_disc hzf (hown z hzf)
  · rw [List.isChain_map]
    exact hc.imp fun x y e => congrArg i ((congrArg (fun d => d.1.1) e).symm.trans
      (vert_next S₁.toMap x))
  · rw [Option.mem_def, List.getLast?_map] at hd
    obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 hd
    exact congrArg i ((congrArg (fun d => d.1.1) (hl z hz)).symm.trans (vert_next S₁.toMap z))
  · exact hv.trans (congrArg i (S₁.vert_discBase (σ c)).symm)

end Band

end ShortProofs.TuraevViroExtended
