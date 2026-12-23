/-
A path of a spine slid to a chord beside it, with prescribed labels.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.DiscMoves.ChordDisc
import Canon.Lemmas.ShortProofs.TuraevViro.Reposition.Proofs.Slide
import Canon.Lemmas.ShortProofs.TuraevViro.Reposition.SpineImage
import Mathlib.Logic.Equiv.Fintype

/-!
# A path slid to a chord

A triangulated surface with a planar model has a spine of circles and paths in the closed lower
half and a crosscut of its cell beside one of the paths.  Some triangulation of the surface has a
chord with prescribed labels along the crosscut, with the cell cut into the disc between path and
chord and a second disc, neither with other edges between its rim vertices, and one isotopy fixed
on the circles lowers the chord and the paths.

When the surface is a disc with holes on the axis and the spine is a tree whose other paths end
right of the path slid, or all but one which ends further left, there is such a crosscut.

## Main definitions

* `HasSlidChord`: a triangulation with the slid chord beside the old spine.

## Main results

* `exists_perm_map`: finitely many points moved to others, finitely many kept.
* `exists_slide_chord`: the slide along a given crosscut.
* `hasSlidChord_below`, `hasSlidChord_between`: the slides in a disc with holes on the axis.
-/

open Set Function Metric Manifold BordismB AbstractSimplicialComplex TriangulationB TuraevViro
  TuraevViro.Surfaces
open scoped Topology Manifold unitInterval

noncomputable section

namespace ShortProofs.TuraevViroExtended

open DiscMoves

/-- Finitely many different points are moved to finitely many others by a permutation which keeps
a finite set away from both. -/
theorem exists_perm_map {V : Type*} {k : ℕ} {a b : Fin k → V} (ha : Injective a) (hb : Injective b)
    {F : Set V} (haF : ∀ l, a l ∉ F) (hbF : ∀ l, b l ∉ F) :
    ∃ g : Equiv.Perm V, (∀ l, g (a l) = b l) ∧ ∀ x ∈ F, g x = x := by
  classical
  let S : Set V := range a ∪ range b
  have : Finite S := ((finite_range a).union (finite_range b)).to_subtype
  have : Fintype S := Fintype.ofFinite _
  let a' : Fin k → S := fun l => ⟨a l, Or.inl ⟨l, rfl⟩⟩
  let b' : Fin k → S := fun l => ⟨b l, Or.inr ⟨l, rfl⟩⟩
  have ha' : Injective a' := fun l m e => ha (congrArg Subtype.val e)
  have hb' : Injective b' := fun l m e => hb (congrArg Subtype.val e)
  let e : {x // x ∈ range a'} ≃ {x // x ∈ range b'} :=
    (Equiv.ofInjective a' ha').symm.trans (Equiv.ofInjective b' hb')
  let g : Equiv.Perm V := Equiv.Perm.ofSubtype e.extendSubtype
  refine ⟨g, fun l => ?_, fun x hx => Equiv.Perm.ofSubtype_apply_of_not_mem _ ?_⟩
  · refine (Equiv.Perm.ofSubtype_apply_of_mem _ (show a l ∈ S from Or.inl ⟨l, rfl⟩)).trans ?_
    show (e.extendSubtype (a' l) : V) = b l
    rw [Equiv.extendSubtype_apply_of_mem _ _ ⟨l, rfl⟩]
    show ((Equiv.ofInjective b' hb' ((Equiv.ofInjective a' ha').symm ⟨a' l, _⟩) : S) : V) = b l
    rw [Equiv.ofInjective_symm_apply ha' l]
    rfl
  · rintro (⟨l, rfl⟩ | ⟨l, rfl⟩)
    exacts [haF l hx, hbF l hx]

variable {N : ClosedOrientedManifold 1} {S : BordismB (ClosedOrientedManifold.empty 1) N}
  {reversed : Bool} {ι : Type} {p : ι → N.carrier} {V : Type*} [LinearOrder V]
  {Q : ∀ T : SurfaceTriangulation reversed S p, (Fin T.triangulation.numVertices → V) → Prop}

open Classical in
/-- **A path slid to a chord.**  The crosscut `c` runs between the ends of the run `u` of sides
over the path `v l₀`, in its direction, and `P` lowers it with the closed lower half, where the
paths run.  Some triangulation has the property, the chord with the inner labels `z` and the two
discs beside it, the spine with its points and labels, and one isotopy fixed on the circles lowers
the chord and the paths. -/
theorem exists_slide_chord [Infinite V] [PreconnectedSpace S.carrier] [T2Space S.carrier]
    {F : S.carrier → ℂ} (hF : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) 1 F) (hFi : Injective F)
    (hFd : ∀ z, Bijective (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) F z))
    {T : SurfaceTriangulation reversed S p} {ρ : Fin T.triangulation.numVertices → V}
    (hρ : StrictMono ρ) {U : Type*} [Fintype U] [DecidableEq U] {w : List U}
    {D : Finset (Finset U)} (hd : Disc w D) {π : U → Fin T.triangulation.numVertices}
    (hπ : IsImmersed π w D)
    (hD : ∀ s, s ∈ T.triangulation.faces ↔ s.Nonempty ∧ ∃ t ∈ D, s ⊆ t.image π)
    (hturn : ∀ a b c, (a, b) ∈ sides w → (b, c) ∈ sides w → π a ≠ π c)
    (hone : ∃ s ∈ sides w, ∀ s' ∈ sides w,
      ({π s'.1, π s'.2} : Finset (Fin T.triangulation.numVertices)) = {π s.1, π s.2} → s' = s)
    {q : (U → ℝ) → ℂ} (hq : IsCoordinates q w D) {χ : ℂ → S.carrier} (hcell : IsCell χ)
    (hχ : ∀ y ∈ discBody D, ∃ hy : affineImage π y ∈ T.triangulation.complex.stdRealization,
      χ (q y) = T.triangulation.toHomeomorph ⟨_, hy⟩)
    {κ : S.carrier → ℂ} {k : ℕ} {cen rad : Fin k → ℝ}
    (hcirc : rimPoints κ cen rad ⊆ χ '' sphere 0 1)
    {N' : ℕ} {m : Fin N' → ℕ} (hm : ∀ l, 0 < m l)
    {v : ∀ l, Fin (m l + 1) → Fin T.triangulation.numVertices} (hv : ∀ l, Injective (v l))
    (hside : ∀ l (a : Fin (m l)), ∃ s ∈ sides w,
      ({π s.1, π s.2} : Finset _) = {v l a.castSucc, v l a.succ})
    {α : Fin N' → ℝ → S.carrier}
    (hαv : ∀ l, IsPathCurve (L := T.triangulation.complex) T.triangulation.toHomeomorph (v l) (α l))
    {o : S.carrier} {e' : Fin N' → S.carrier} (hα : ∀ l, IsLowerArc κ cen rad o (e' l) (α l))
    (ho : o ∈ rimPoints κ cen rad) (he' : ∀ l, e' l ∈ rimPoints κ cen rad) {l₀ : Fin N'}
    {c : ℝ → ℂ} {i j : U} {u u' : List U} {P : I → S.carrier → S.carrier} (hc : IsCrosscut c)
    (hrot : w ~r i :: u ++ j :: u')
    (hcase : ((i :: u ++ [j]).map π = List.ofFn (v l₀) ∧ c 0 = q (Pi.single i 1) ∧
        c 1 = q (Pi.single j 1)) ∨
      ((i :: u ++ [j]).map π = (List.ofFn (v l₀)).reverse ∧ c 0 = q (Pi.single j 1) ∧
        c 1 = q (Pi.single i 1)))
    (hP : IsIsotopyFixing (rimPoints κ cen rad) P)
    (hdown : ∀ y, y ∉ rimPoints κ cen rad → (κ y).im ≤ 0 → (κ (P 1 y)).im < 0)
    (hlow : IsLowerArc κ cen rad o (e' l₀) (P 1 ∘ χ ∘ c))
    {n : ℕ} (hn : 0 < n) {z : Fin n → V} (hz : Injective z)
    (hzw : ∀ l, z l ∉ rimImage (ρ ∘ π) w)
    (hflip : IsFlipStable Q (rimImage (ρ ∘ π) w)) (hmerge : IsMergeStable Q (rimImage (ρ ∘ π) w))
    (hQ : Q T ρ) :
    let U₂ := U ⊕ ChordNames n (i :: u ++ j :: u').length
    let zs : List U₂ := (List.finRange n).map fun a => .inr (.inl a)
    ∃ (T' : SurfaceTriangulation reversed S p) (ρ' : Fin T'.triangulation.numVertices → V)
      (π' : U₂ → Fin T'.triangulation.numVertices) (D₁ D₂ : Finset (Finset U₂))
      (v' : ∀ l, Fin (m l + 1) → Fin T'.triangulation.numVertices)
      (vc : Fin (n + 2) → Fin T'.triangulation.numVertices) (β : ℝ → S.carrier)
      (R : I → S.carrier → S.carrier), StrictMono ρ' ∧ Q T' ρ' ∧
      (Disc (.inl i :: u.map .inl ++ .inl j :: zs.reverse) D₁ ∧
        Disc (.inl j :: u'.map .inl ++ .inl i :: zs) D₂ ∧
        (∀ t ∈ D₁, ∀ s ∈ D₂, ∀ x ∈ t, x ∈ s → x = .inl i ∨ x = .inl j ∨ x ∈ zs) ∧
        Disc (w.map .inl) (D₁ ∪ D₂) ∧ IsImmersed π' (w.map .inl) (D₁ ∪ D₂) ∧
        (∀ s, s ∈ T'.triangulation.faces ↔ s.Nonempty ∧ ∃ t ∈ D₁ ∪ D₂, s ⊆ t.image π') ∧
        (∀ a ∈ w, ρ' (π' (.inl a)) = ρ (π a)) ∧
        (IsImmersed (id : U₂ → U₂) (.inl i :: u.map .inl ++ .inl j :: zs.reverse) D₁ ∧
          IsImmersed (id : U₂ → U₂) (.inl j :: u'.map .inl ++ .inl i :: zs) D₂) ∧
        (List.ofFn vc = List.map π' (.inl i :: zs ++ [.inl j]) ∨
          List.ofFn vc = (List.map π' (.inl i :: zs ++ [.inl j])).reverse)) ∧
      SamePoints T.triangulation T'.triangulation ρ ρ'
        {y | ∃ s ∈ sides (w.map (ρ ∘ π)), y = {s.1, s.2}} ∧
      (∀ l a, ρ' (v' l a) = ρ (v l a)) ∧
      (∀ l, IsPathCurve (L := T'.triangulation.complex) T'.triangulation.toHomeomorph
        (v' l) (α l)) ∧
      (Injective vc ∧ ρ' (vc 0) = ρ (v l₀ 0) ∧
        ρ' (vc (Fin.last (n + 1))) = ρ (v l₀ (Fin.last (m l₀))) ∧
        (∀ a : Fin n, ρ' (vc a.castSucc.succ) = z a) ∧
        ∀ a : Fin (n + 1), ({vc a.castSucc, vc a.succ} : Finset _) ∈ T'.triangulation.faces) ∧
      IsPathCurve (L := T'.triangulation.complex) T'.triangulation.toHomeomorph vc β ∧
      IsIsotopyFixing (rimPoints κ cen rad) R ∧
      IsLowerArc κ cen rad o (e' l₀) (R 1 ∘ β) ∧
      (∀ l, IsLowerArc κ cen rad o (e' l) (R 1 ∘ α l)) ∧
      ∀ s ∈ Ioo (0 : ℝ) 1, β s ∉ χ '' sphere 0 1 := by
  intro U₂ zs
  have hperm := hrot.perm
  have hnd : (i :: u ++ j :: u').Nodup := hperm.nodup_iff.1 hd.nodup
  have hmem : ∀ {a}, a ∈ i :: u ++ j :: u' → a ∈ w := fun ha => hperm.mem_iff.2 ha
  have hiw : i ∈ w := hmem List.mem_cons_self
  have hjw : j ∈ w := hmem (List.mem_append_right _ List.mem_cons_self)
  have hij : i ≠ j :=
    (List.nodup_append.1 hnd).2.2 i List.mem_cons_self j List.mem_cons_self
  -- the ends of the run
  have hh : ((i :: u ++ [j]).map π).head? = some (π i) := rfl
  have hl : ((i :: u ++ [j]).map π).getLast? = some (π j) := by
    rw [List.getLast?_map, List.getLast?_concat]
    rfl
  have h0 : (List.ofFn (v l₀)).head? = some (v l₀ 0) := by
    rw [List.ofFn_succ]
    rfl
  have h1 : (List.ofFn (v l₀)).getLast? = some (v l₀ (Fin.last _)) := by
    rw [List.ofFn_succ', List.concat_eq_append, List.getLast?_concat]
  have hv01 : v l₀ 0 ≠ v l₀ (Fin.last _) := fun h => by
    have := congrArg Fin.val (hv l₀ h)
    simp at this
    exact absurd this.symm (hm l₀).ne'
  obtain ⟨σ₀, hends⟩ : ∃ σ₀ : Bool, π (cond σ₀ i j) = v l₀ 0 ∧
      π (cond σ₀ j i) = v l₀ (Fin.last _) ∧ c 0 = q (Pi.single (cond σ₀ i j) 1) ∧
      c 1 = q (Pi.single (cond σ₀ j i) 1) := by
    rcases hcase with ⟨e, hc⟩ | ⟨e, hc⟩
    · rw [e] at hh hl
      exact ⟨true, Option.some.inj (hh.symm.trans h0), Option.some.inj (hl.symm.trans h1), hc⟩
    · rw [e] at hh hl
      rw [List.head?_reverse] at hh
      rw [List.getLast?_reverse] at hl
      exact ⟨false, Option.some.inj (hl.symm.trans h0), Option.some.inj (hh.symm.trans h1), hc⟩
  have hπij : (ρ ∘ π) i ≠ (ρ ∘ π) j := fun e => by
    have e' := hρ.injective e
    cases σ₀
    · exact hv01 (hends.1.symm.trans (e'.symm.trans hends.2.1))
    · exact hv01 (hends.1.symm.trans (e'.trans hends.2.1))
  obtain ⟨π₂, D₁, D₂, hinl, hinr, hout, hd₁, hd₂, hmeet, himms, hdu, himm, -⟩ :=
    exists_chordDiscs (π := ρ ∘ π) hnd
      (hperm.length_eq ▸ hd.three_le_length)
      (fun s hs => hρ.injective.ne (hπ.side_ne s ((mem_sides_iff_of_isRotated hrot).1 hs)))
      hπij hn
  -- the rims back on `w`
  have hrot' : (i :: u ++ j :: u').map Sum.inl ~r w.map (Sum.inl : U → U₂) := (hrot.map _).symm
  have hd' : Disc (w.map (Sum.inl : U → U₂)) (D₁ ∪ D₂) := by
    obtain ⟨r, hr⟩ := hrot'
    rw [← hr, List.rotate_eq_drop_append_take_mod]
    exact Disc.rotate_append _ _ (by rw [List.take_append_drop]; exact hdu)
  have hsd : ∀ {s}, s ∈ sides (w.map (Sum.inl : U → U₂)) ↔
      s ∈ sides ((i :: u ++ j :: u').map Sum.inl) :=
    fun {s} => mem_sides_iff_of_isRotated hrot'
  have hmw : ∀ {x : U₂}, x ∈ w.map Sum.inl ↔ x ∈ (i :: u ++ j :: u').map Sum.inl :=
    fun {x} => hrot'.perm.mem_iff.symm
  -- the direction of the chord and the labels
  let τ : Fin n → Fin n := fun a => if σ₀ then a else a.rev
  have hτ : Injective τ := fun a b e => by
    cases σ₀ <;> simpa [τ] using e
  have hrimeq : rimImage (ρ ∘ π) (i :: u ++ j :: u') = rimImage (ρ ∘ π) w := by
    ext x
    exact (hperm.map _).mem_iff.symm
  obtain ⟨g, hg, hgF⟩ := exists_perm_map (a := fun a => π₂ (.inr (.inl (τ a))))
    (hinr.comp (Sum.inl_injective.comp hτ)) hz (fun a => hrimeq ▸ hout _) hzw
  have hlab : ∀ a ∈ w, (g ∘ π₂) (Sum.inl a) = ρ (π a) := fun a ha => by
    show g (π₂ (Sum.inl a)) = _
    rw [hinl]
    exact hgF _ (List.mem_map_of_mem ha)
  have himm' : IsImmersed (g ∘ π₂) (w.map (Sum.inl : U → U₂)) (D₁ ∪ D₂) :=
    (himm.comp g.injective).congr_rim (fun _ => hmw) fun _ => hsd
  -- the chord
  let L : List U₂ := .inl i :: zs ++ [.inl j]
  have hLlen : L.length = n + 2 := by simp [L, zs]
  let f : Fin (n + 1 + 1) → U₂ := fun a => L[(a : ℕ)]'(by omega)
  have hLnd : L.Nodup := by
    have hz' : zs.Nodup :=
      (List.nodup_finRange n).map (Sum.inr_injective.comp Sum.inl_injective)
    simp only [L, List.cons_append, List.nodup_cons, List.nodup_append, List.mem_append,
      List.mem_singleton, not_or]
    refine ⟨⟨by simp [zs], fun e => hij (Sum.inl_injective e)⟩, hz',
      ⟨List.not_mem_nil, List.nodup_nil⟩,
      fun x hx y hy => ?_⟩
    obtain ⟨b, -, rfl⟩ := List.mem_map.1 hx
    simp [hy]
  have hf : Injective f := fun a b e => Fin.ext ((hLnd.getElem_inj_iff).1 e)
  have hf0 : f 0 = .inl i := rfl
  have hfl : f (Fin.last _) = .inl j := by
    show L[n + 1]'(by omega) = _
    simp [L, zs]
  have hfz : ∀ a : Fin n, f a.castSucc.succ = .inr (.inl a) := fun a => by
    show L[(a : ℕ) + 1]'(by omega) = _
    simp [L, zs]
  have hfout : ∀ a, a ≠ 0 → a ≠ Fin.last (n + 1) → f a ∉ w.map Sum.inl := fun a h0 h1 => by
    obtain ⟨b, rfl⟩ : ∃ b : Fin n, a = b.castSucc.succ := by
      obtain ⟨b, rfl⟩ := Fin.exists_succ_eq.2 h0
      have hb : b ≠ Fin.last n := fun e => h1 (by rw [e, Fin.succ_last])
      obtain ⟨c', rfl⟩ := Fin.exists_castSucc_eq.2 hb
      exact ⟨c', rfl⟩
    simp [hfz]
  have hfedge : ∀ a : Fin (n + 1), ∃ t ∈ D₁ ∪ D₂, f a.castSucc ∈ t ∧ f a.succ ∈ t := fun a => by
    have hp : (f a.castSucc, f a.succ) ∈ pairs L :=
      mem_pairs_of_getElem (l := L) (k := a) (by omega)
    have hs : (f a.castSucc, f a.succ) ∈ sides (.inl j :: u'.map .inl ++ .inl i :: zs) := by
      rw [sides, List.cons_append (as := u'.map Sum.inl)]
      simp only [List.take_succ_cons, List.take_zero]
      rw [show (.inl j :: (u'.map Sum.inl ++ .inl i :: zs)) ++ [.inl j] =
        ((Sum.inl j : U₂) :: u'.map Sum.inl) ++ L by simp [L]]
      rw [show L = Sum.inl i :: (zs ++ [Sum.inl j]) from rfl] at hp ⊢
      rw [pairs_append_cons]
      exact List.mem_append_right _ hp
    obtain ⟨t, ht, h1, h2⟩ := hd₂.exists_mem_side hs
    exact ⟨t, Finset.mem_union_right _ ht, h1, h2⟩
  let v₂ : Fin (n + 1 + 1) → U₂ := fun a => if σ₀ then f a else f a.rev
  have hv₂ : Injective v₂ := fun a b e => by
    cases σ₀ <;> simpa [v₂, hf.eq_iff] using e
  obtain ⟨ha₀, hb₀, hv0, hvl⟩ : cond σ₀ i j ∈ w ∧ cond σ₀ j i ∈ w ∧
      v₂ 0 = .inl (cond σ₀ i j) ∧ v₂ (Fin.last (n + 1)) = .inl (cond σ₀ j i) := by
    cases σ₀
    · exact ⟨hjw, hiw, by simp [v₂, hfl], by simp [v₂, hf0]⟩
    · exact ⟨hiw, hjw, by simp [v₂, hf0], by simp [v₂, hfl]⟩
  have hv₂out : ∀ a, a ≠ 0 → a ≠ Fin.last (n + 1) → v₂ a ∉ w.map Sum.inl := fun a h0 h1 => by
    cases σ₀
    · simp only [v₂, Bool.false_eq_true, if_false]
      exact hfout _ (fun e => h1 (by simpa using congrArg Fin.rev e))
        (fun e => h0 (by simpa using congrArg Fin.rev e))
    · simpa [v₂] using hfout a h0 h1
  have hv₂edge : ∀ a : Fin (n + 1), ∃ t ∈ D₁ ∪ D₂, v₂ a.castSucc ∈ t ∧ v₂ a.succ ∈ t := fun a => by
    cases σ₀
    · obtain ⟨t, ht, h1, h2⟩ := hfedge a.rev
      exact ⟨t, ht, by simpa [v₂, Fin.rev_castSucc] using h2, by simpa [v₂, Fin.rev_succ] using h1⟩
    · simpa [v₂] using hfedge a
  have hv₂z : ∀ a : Fin n, v₂ a.castSucc.succ = .inr (.inl (τ a)) := fun a => by
    cases σ₀
    · simp only [v₂, τ, Bool.false_eq_true, if_false, Fin.rev_succ, Fin.rev_castSucc]
      rw [← Fin.succ_castSucc]
      exact hfz _
    · simpa [v₂, τ] using hfz a
  obtain ⟨T', ρ', π', v', β, R, hρ', hQ', hπ', hD', hin', hlab', hsame, hv', hαv', hβ, hR, hβlow,
      hαlow, hoff⟩ :=
    exists_slide_lowered hF hFi hFd hρ hd hπ hD hturn hone hq hcell hχ hcirc hc ha₀ hb₀
      hends.2.2.1 hends.2.2.2
      hP hdown hlow hm hv hside hαv hα ho he' Sum.inl_injective hd' himm' hlab
      (by omega : 2 ≤ n + 1) hv₂ hv0 hvl hv₂out hv₂edge hflip hmerge hQ
  have hlabv : ∀ a, ρ' (π' (v₂ a)) = g (π₂ (v₂ a)) := fun a => by
    obtain ⟨b, hb⟩ : ∃ b : Fin (n + 1), a = b.castSucc ∨ a = b.succ := by
      rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨b, rfl⟩
      exacts [⟨0, Or.inl rfl⟩, ⟨b, Or.inr rfl⟩]
    obtain ⟨t, ht, h1, h2⟩ := hv₂edge b
    exact hin' t ht _ (by rcases hb with rfl | rfl <;> assumption)
  have hofFn : List.ofFn (π' ∘ v₂) = L.map π' ∨ List.ofFn (π' ∘ v₂) = (L.map π').reverse := by
    have hfL : List.ofFn f = L :=
      List.ext_getElem (by simp only [List.length_ofFn]; omega) fun a h₁ h₂ => by
        rw [List.getElem_ofFn]
    cases σ₀
    · refine Or.inr (List.ext_getElem (by
        simp only [List.length_ofFn, List.length_reverse, List.length_map]
        omega) fun a h₁ h₂ => ?_)
      rw [List.getElem_ofFn, List.getElem_reverse, List.getElem_map]
      simp only [v₂, f, comp_apply, Bool.false_eq_true, if_false, Fin.val_rev, List.length_map]
      congr 2
      simp only [List.length_ofFn] at h₁
      omega
    · exact Or.inl (by rw [← List.map_ofFn, show v₂ = f from funext fun a => by simp [v₂], hfL])
  refine ⟨T', ρ', π', D₁, D₂, v', π' ∘ v₂, β, R, hρ', hQ',
    ⟨hd₁, hd₂, hmeet, hd', hπ', hD', hlab', himms, hofFn⟩, hsame, hv', hαv',
    ⟨fun a b e => ?_, ?_, ?_, fun a => ?_, fun a => ?_⟩, hβ, hR, hβlow, hαlow, hoff⟩
  · have key : ∀ a, ∃ t ∈ D₁ ∪ D₂, v₂ a ∈ t := fun a => by
      rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨b, rfl⟩
      exacts [(hv₂edge 0).imp fun t h => ⟨h.1, h.2.1⟩, (hv₂edge b).imp fun t h => ⟨h.1, h.2.2⟩]
    obtain ⟨t, ht, hat⟩ := key a
    obtain ⟨s, hs, hbs⟩ := key b
    by_cases haw : v₂ a ∈ w.map Sum.inl
    · by_cases hbw : v₂ b ∈ w.map Sum.inl
      · have : ∀ a, v₂ a ∈ w.map Sum.inl → a = 0 ∨ a = Fin.last (n + 1) := fun a h => by
          by_contra hcon
          rw [not_or] at hcon
          exact hv₂out a hcon.1 hcon.2 h
        have hne : π' (v₂ 0) ≠ π' (v₂ (Fin.last _)) := fun e => by
          have e' := congrArg ρ' e
          rw [hv0, hvl, hlab' _ ha₀, hlab' _ hb₀, hends.1, hends.2.1] at e'
          exact hv01 (hρ.injective e')
        rcases this a haw with rfl | rfl <;> rcases this b hbw with rfl | rfl
        exacts [rfl, absurd e hne, absurd e.symm hne, rfl]
      · exact (hv₂ (hπ'.injOn_inner s hs _ hbs t ht _ hat hbw e.symm)).symm
    · exact hv₂ (hπ'.injOn_inner t ht _ hat s hs _ hbs haw e)
  · show ρ' (π' (v₂ 0)) = _
    rw [hv0, hlab' _ ha₀, hends.1]
  · show ρ' (π' (v₂ (Fin.last _))) = _
    rw [hvl, hlab' _ hb₀, hends.2.1]
  · exact (hlabv _).trans (by rw [hv₂z]; exact hg a)
  · obtain ⟨t, ht, h1, h2⟩ := hv₂edge a
    refine (hD' _).2 ⟨Finset.insert_nonempty _ _, t, ht, ?_⟩
    simp only [comp_apply, Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact ⟨Finset.mem_image_of_mem π' h1, Finset.mem_image_of_mem π' h2⟩

variable {U : Type*} [DecidableEq U] {k N' : ℕ} {m : Fin N' → ℕ}

open Classical in
/-- A triangulation with the property has the path `v l₀` and, beside it, a chord with the inner
labels `z` between the same ends, which is off the circles and the paths in between and cuts the
cell into the disc between path and chord and a second one; the spine keeps its labels and points,
and one isotopy fixed on the circles lowers the chord and the paths. -/
def HasSlidChord (Q : ∀ T : SurfaceTriangulation reversed S p,
      (Fin T.triangulation.numVertices → V) → Prop) (T : SurfaceTriangulation reversed S p)
    (ρ : Fin T.triangulation.numVertices → V) (π : U → Fin T.triangulation.numVertices)
    (w : List U) (κ : S.carrier → ℂ) (cen rad : Fin k → ℝ) (o : S.carrier)
    (e' : Fin N' → S.carrier) (v : ∀ l, Fin (m l + 1) → Fin T.triangulation.numVertices)
    (α : Fin N' → ℝ → S.carrier) (l₀ : Fin N') {n : ℕ} (z : Fin n → V) : Prop :=
  ∃ (i j : U) (u u' : List U), w ~r i :: u ++ j :: u' ∧
    ((i :: u ++ [j]).map π = List.ofFn (v l₀) ∨
      (i :: u ++ [j]).map π = (List.ofFn (v l₀)).reverse) ∧
    let U₂ := U ⊕ ChordNames n (i :: u ++ j :: u').length
    let zs : List U₂ := (List.finRange n).map fun a => .inr (.inl a)
    let w₁ : List U₂ := .inl i :: u.map .inl ++ .inl j :: zs.reverse
    let w₂ : List U₂ := .inl j :: u'.map .inl ++ .inl i :: zs
    ∃ (T' : SurfaceTriangulation reversed S p) (ρ' : Fin T'.triangulation.numVertices → V)
      (π' : U₂ → Fin T'.triangulation.numVertices) (D₁ D₂ : Finset (Finset U₂))
      (v' : ∀ l, Fin (m l + 1) → Fin T'.triangulation.numVertices)
      (vc : Fin (n + 2) → Fin T'.triangulation.numVertices) (β : ℝ → S.carrier)
      (R : I → S.carrier → S.carrier), StrictMono ρ' ∧ Q T' ρ' ∧
      (Disc w₁ D₁ ∧ Disc w₂ D₂ ∧
        (∀ t ∈ D₁, ∀ s ∈ D₂, ∀ x ∈ t, x ∈ s → x = .inl i ∨ x = .inl j ∨ x ∈ zs) ∧
        Disc (w.map Sum.inl) (D₁ ∪ D₂) ∧ IsImmersed π' (w.map Sum.inl) (D₁ ∪ D₂) ∧
        (∀ s, s ∈ T'.triangulation.faces ↔ s.Nonempty ∧ ∃ t ∈ D₁ ∪ D₂, s ⊆ t.image π') ∧
        (∀ a ∈ w, ρ' (π' (.inl a)) = ρ (π a)) ∧
        (IsImmersed id w₁ D₁ ∧ IsImmersed id w₂ D₂) ∧
        (List.ofFn vc = List.map π' (.inl i :: zs ++ [.inl j]) ∨
          List.ofFn vc = (List.map π' (.inl i :: zs ++ [.inl j])).reverse)) ∧
      SamePoints T.triangulation T'.triangulation ρ ρ'
        {y | ∃ s ∈ sides (w.map (ρ ∘ π)), y = {s.1, s.2}} ∧
      (∀ l a, ρ' (v' l a) = ρ (v l a)) ∧
      (∀ l, IsPathCurve (L := T'.triangulation.complex) T'.triangulation.toHomeomorph
        (v' l) (α l)) ∧
      (Injective vc ∧ ρ' (vc 0) = ρ (v l₀ 0) ∧
        ρ' (vc (Fin.last (n + 1))) = ρ (v l₀ (Fin.last (m l₀))) ∧
        (∀ a : Fin n, ρ' (vc a.castSucc.succ) = z a) ∧
        ∀ a : Fin (n + 1), ({vc a.castSucc, vc a.succ} : Finset _) ∈ T'.triangulation.faces) ∧
      IsPathCurve (L := T'.triangulation.complex) T'.triangulation.toHomeomorph vc β ∧
      IsIsotopyFixing (rimPoints κ cen rad) R ∧
      IsLowerArc κ cen rad o (e' l₀) (R 1 ∘ β) ∧
      (∀ l, IsLowerArc κ cen rad o (e' l) (R 1 ∘ α l)) ∧
      ∀ s ∈ Ioo (0 : ℝ) 1, β s ∉ rimPoints κ cen rad ∧ ∀ l, ∀ t ∈ Icc (0 : ℝ) 1, β s ≠ α l t

variable [Infinite V] [PreconnectedSpace S.carrier]

open Classical in
/-- The slide, once every cell glued along the spine has the crosscut. -/
private theorem hasSlidChord_of_crosscut [T2Space S.carrier]
    {F : S.carrier → ℂ} (hF : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) 1 F) (hFi : Injective F)
    (hFd : ∀ z, Bijective (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) F z))
    {T : SurfaceTriangulation reversed S p} {ρ : Fin T.triangulation.numVertices → V}
    (hρ : StrictMono ρ) [Fintype U] {w : List U} {D : Finset (Finset U)} (hd : Disc w D)
    {π : U → Fin T.triangulation.numVertices} (hπ : IsImmersed π w D)
    (hD : ∀ s, s ∈ T.triangulation.faces ↔ s.Nonempty ∧ ∃ t ∈ D, s ⊆ t.image π)
    (hturn : ∀ a b c, (a, b) ∈ sides w → (b, c) ∈ sides w → π a ≠ π c)
    (hone : ∃ s ∈ sides w, ∀ s' ∈ sides w,
      ({π s'.1, π s'.2} : Finset (Fin T.triangulation.numVertices)) = {π s.1, π s.2} → s' = s)
    {κ : S.carrier → ℂ} {cen rad : Fin k → ℝ}
    (hrim : ∀ x ∈ rimPoints κ cen rad, ∃ s ∈ sides w,
      x ∈ T.triangulation.simplex {π s.1, π s.2})
    (hm : ∀ l, 0 < m l) {v : ∀ l, Fin (m l + 1) → Fin T.triangulation.numVertices}
    (hv : ∀ l, Injective (v l))
    (hedge : ∀ l (a : Fin (m l)), ∃ s ∈ sides w,
      ({π s.1, π s.2} : Finset _) = {v l a.castSucc, v l a.succ})
    (hspine : ∀ s ∈ sides w, (∃ l, ∃ a : Fin (m l),
        ({π s.1, π s.2} : Finset _) = {v l a.castSucc, v l a.succ}) ∨
      T.triangulation.simplex {π s.1, π s.2} ⊆ rimPoints κ cen rad)
    {α : Fin N' → ℝ → S.carrier}
    (hαv : ∀ l, IsPathCurve (L := T.triangulation.complex) T.triangulation.toHomeomorph (v l) (α l))
    {o : S.carrier} {e' : Fin N' → S.carrier} (hα : ∀ l, IsLowerArc κ cen rad o (e' l) (α l))
    (ho : o ∈ rimPoints κ cen rad) (he' : ∀ l, e' l ∈ rimPoints κ cen rad) {l₀ : Fin N'}
    (hcross : ∀ (q : (U → ℝ) → ℂ) (χ : ℂ → S.carrier), IsCoordinates q w D → IsCell χ →
      (∀ y ∈ discBody D, ∃ hy : affineImage π y ∈ T.triangulation.complex.stdRealization,
        χ (q y) = T.triangulation.toHomeomorph ⟨_, hy⟩) →
      χ '' sphere 0 1 ⊆ rimPoints κ cen rad ∪ ⋃ l, α l '' Icc 0 1 →
      ∃ (c : ℝ → ℂ) (i j : U) (u u' : List U) (P : I → S.carrier → S.carrier), IsCrosscut c ∧
        w ~r i :: u ++ j :: u' ∧
        (((i :: u ++ [j]).map π = List.ofFn (v l₀) ∧ c 0 = q (Pi.single i 1) ∧
            c 1 = q (Pi.single j 1)) ∨
          ((i :: u ++ [j]).map π = (List.ofFn (v l₀)).reverse ∧ c 0 = q (Pi.single j 1) ∧
            c 1 = q (Pi.single i 1))) ∧
        IsIsotopyFixing (rimPoints κ cen rad) P ∧
        (∀ y, y ∉ rimPoints κ cen rad → (κ y).im ≤ 0 → (κ (P 1 y)).im < 0) ∧
        IsLowerArc κ cen rad o (e' l₀) (P 1 ∘ χ ∘ c))
    {n : ℕ} (hn : 0 < n) {z : Fin n → V} (hz : Injective z)
    (hzw : ∀ l, z l ∉ rimImage (ρ ∘ π) w)
    (hflip : IsFlipStable Q (rimImage (ρ ∘ π) w)) (hmerge : IsMergeStable Q (rimImage (ρ ∘ π) w))
    (hQ : Q T ρ) : HasSlidChord Q T ρ π w κ cen rad o e' v α l₀ z := by
  obtain ⟨q, hq⟩ := hd.exists_coordinates
  obtain ⟨χ, hcell, hχ⟩ := exists_isCell (L := T.triangulation.complex)
    T.triangulation.toHomeomorph hd hπ hD hturn hq
  have hcirc : rimPoints κ cen rad ⊆ χ '' sphere 0 1 := fun x hx => by
    obtain ⟨s, hs, y, hy, rfl⟩ := hrim x hx
    obtain ⟨b, hb, hby⟩ := exists_affineImage_eq π (s := {s.1, s.2})
      (x := (y : Fin T.triangulation.numVertices → ℝ))
      (by rw [Finset.image_insert, Finset.image_singleton]; exact hy)
    have hbr : b ∈ rimBody w := mem_iUnion₂.2 ⟨s, hs, hb⟩
    obtain ⟨_, e⟩ := hχ b (hd.rimBody_subset hbr)
    exact ⟨q b, (hq.mem_sphere b (hd.rimBody_subset hbr)).2 hbr,
      e.trans (congrArg T.triangulation.toHomeomorph (Subtype.ext hby))⟩
  obtain ⟨c, i, j, u, u', P, hc, hrot, hcase, hP, hdown, hlow⟩ := hcross q χ hq hcell hχ
    (image_sphere_subset hq hχ hv hαv fun s hs =>
      (hspine s hs).imp_right fun h y hy hy' => h (mem_image_of_mem _ hy))
  obtain ⟨T', ρ', π', D₁, D₂, v', vc, β, R, hρ', hQ', hdiscs, hsame, hv', hαv', hvc, hβ, hR, hβlow,
      hαlow, hoff⟩ := exists_slide_chord hF hFi hFd hρ hd hπ hD hturn hone hq hcell hχ hcirc hm hv
    hedge hαv hα ho he' hc hrot hcase hP hdown hlow hn hz hzw hflip hmerge hQ
  exact ⟨i, j, u, u', hrot, hcase.imp And.left And.left, T', ρ', π', D₁, D₂, v', vc, β, R, hρ', hQ',
    hdiscs, hsame, hv', hαv', hvc, hβ, hR, hβlow, hαlow, fun s hs =>
      ⟨fun h => hoff s hs (hcirc h), fun l t ht e => hoff s hs
        (e ▸ (hαv l).mem_image_sphere hq hd hχ (hm l) (hv l) (hedge l) ht)⟩⟩

open Classical in
/-- **A branch slid below.**  Every other path runs along the path `l₀` up to some time, then
apart from it, and ends right of it. -/
theorem hasSlidChord_below [CompactSpace S.carrier]
    {F : S.carrier → ℂ} (hF : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) 1 F) (hFi : Injective F)
    (hFd : ∀ z, Bijective (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) F z))
    {T : SurfaceTriangulation reversed S p} {ρ : Fin T.triangulation.numVertices → V}
    (hρ : StrictMono ρ) [Fintype U] {w : List U} {D : Finset (Finset U)} (hd : Disc w D)
    {π : U → Fin T.triangulation.numVertices} (hπ : IsImmersed π w D)
    (hD : ∀ s, s ∈ T.triangulation.faces ↔ s.Nonempty ∧ ∃ t ∈ D, s ⊆ t.image π)
    (hturn : ∀ a b c, (a, b) ∈ sides w → (b, c) ∈ sides w → π a ≠ π c)
    (hone : ∃ s ∈ sides w, ∀ s' ∈ sides w,
      ({π s'.1, π s'.2} : Finset (Fin T.triangulation.numVertices)) = {π s.1, π s.2} → s' = s)
    {κ : S.carrier → ℂ} {cen rad : Fin k → ℝ} (hκ : IsHoledDisc κ cen rad)
    (hrim : ∀ x ∈ rimPoints κ cen rad, ∃ s ∈ sides w,
      x ∈ T.triangulation.simplex {π s.1, π s.2})
    (hm : ∀ l, 0 < m l) {v : ∀ l, Fin (m l + 1) → Fin T.triangulation.numVertices}
    (hv : ∀ l, Injective (v l))
    (hedge : ∀ l (a : Fin (m l)), ∃ s ∈ sides w,
      ({π s.1, π s.2} : Finset _) = {v l a.castSucc, v l a.succ})
    (hspine : ∀ s ∈ sides w, (∃ l, ∃ a : Fin (m l),
        ({π s.1, π s.2} : Finset _) = {v l a.castSucc, v l a.succ}) ∨
      T.triangulation.simplex {π s.1, π s.2} ⊆ rimPoints κ cen rad)
    {α : Fin N' → ℝ → S.carrier}
    (hαv : ∀ l, IsPathCurve (L := T.triangulation.complex) T.triangulation.toHomeomorph (v l) (α l))
    {o : S.carrier} {e' : Fin N' → S.carrier} (hα : ∀ l, IsLowerArc κ cen rad o (e' l) (α l))
    (ho : κ o = 1) (he' : ∀ l, e' l ∈ rimPoints κ cen rad) {a : Fin N' → ℝ}
    (ha : ∀ l, κ (e' l) = a l) {l₀ : Fin N'} (ha₀ : a l₀ < 1)
    (hbranch : ∀ l, l ≠ l₀ → a l ∈ Ioo (a l₀) 1 ∧ ∃ t ∈ Ico (0 : ℝ) 1,
      MapsTo (α l) (Icc 0 t) (α l₀ '' Icc 0 1) ∧ ∀ s ∈ Ioo t 1, α l s ∉ α l₀ '' Icc 0 1)
    {n : ℕ} (hn : 0 < n) {z : Fin n → V} (hz : Injective z)
    (hzw : ∀ l, z l ∉ rimImage (ρ ∘ π) w)
    (hflip : IsFlipStable Q (rimImage (ρ ∘ π) w)) (hmerge : IsMergeStable Q (rimImage (ρ ∘ π) w))
    (hQ : Q T ρ) : HasSlidChord Q T ρ π w κ cen rad o e' v α l₀ z := by
  have : T2Space S.carrier := (hκ.continuous.isClosedEmbedding hκ.injective).isEmbedding.t2Space
  have hb : ∀ l : {l : Fin N' // l ≠ l₀}, ∃ t ∈ Ico (0 : ℝ) 1,
      MapsTo (α l) (Icc 0 t) (α l₀ '' Icc 0 1) ∧ ∀ s ∈ Ioo t 1, α l s ∉ α l₀ '' Icc 0 1 :=
    fun l => (hbranch l l.2).2
  choose t ht hin hout using hb
  refine hasSlidChord_of_crosscut hF hFi hFd hρ hd hπ hD hturn hone hrim hm hv hedge hspine hαv hα
    (mem_rimPoints_of_eq_one ho) he' (fun q χ hq hcell hχ hsub => ?_) hn hz hzw hflip hmerge hQ
  refine hκ.exists_crosscut_below hd hπ hcell hq hχ hturn (hm l₀) (hv l₀) (hedge l₀) (hαv l₀)
    (hα l₀) ho (ha l₀) ha₀ (he' l₀)
    (reachRight_image_Ioo ht (fun l => (hα l.1).continuousOn)
      (fun l s hs => ⟨((hα l.1).inner s ⟨(ht l).1.trans_lt hs.1, hs.2⟩).1,
        ((hα l.1).inner s ⟨(ht l).1.trans_lt hs.1, hs.2⟩).2, hout l s hs⟩)
      (fun l => ⟨(hα l.1).right ▸ he' l.1, (hα l.1).right ▸ ha l.1⟩)
      fun l => (hbranch l l.2).1)
    (hsub.trans ?_)
  refine union_subset (fun _ h => Or.inl (Or.inl h)) (iUnion_subset fun l => ?_)
  rintro _ ⟨s, hs, rfl⟩
  by_cases hl : l = l₀
  · rw [hl]
    exact Or.inl (Or.inr (mem_image_of_mem _ hs))
  rcases le_or_gt s (t ⟨l, hl⟩) with h | h
  · exact Or.inl (Or.inr (hin ⟨l, hl⟩ ⟨hs.1, h⟩))
  rcases hs.2.eq_or_lt with rfl | h₁
  · exact Or.inl (Or.inl ((hα l).right.symm ▸ he' l))
  · exact Or.inr ⟨_, ⟨⟨l, hl⟩, rfl⟩, s, ⟨h, h₁⟩, rfl⟩

open Classical in
/-- **A branch slid between.**  The path `l₁` runs apart from the path `l₀` and ends left of it;
every other path runs along `l₀` up to some time, then apart from it, and ends right of it. -/
theorem hasSlidChord_between [CompactSpace S.carrier]
    {F : S.carrier → ℂ} (hF : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) 1 F) (hFi : Injective F)
    (hFd : ∀ z, Bijective (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) F z))
    {T : SurfaceTriangulation reversed S p} {ρ : Fin T.triangulation.numVertices → V}
    (hρ : StrictMono ρ) [Fintype U] {w : List U} {D : Finset (Finset U)} (hd : Disc w D)
    {π : U → Fin T.triangulation.numVertices} (hπ : IsImmersed π w D)
    (hD : ∀ s, s ∈ T.triangulation.faces ↔ s.Nonempty ∧ ∃ t ∈ D, s ⊆ t.image π)
    (hturn : ∀ a b c, (a, b) ∈ sides w → (b, c) ∈ sides w → π a ≠ π c)
    (hone : ∃ s ∈ sides w, ∀ s' ∈ sides w,
      ({π s'.1, π s'.2} : Finset (Fin T.triangulation.numVertices)) = {π s.1, π s.2} → s' = s)
    {κ : S.carrier → ℂ} {cen rad : Fin k → ℝ} (hκ : IsHoledDisc κ cen rad)
    (hrim : ∀ x ∈ rimPoints κ cen rad, ∃ s ∈ sides w,
      x ∈ T.triangulation.simplex {π s.1, π s.2})
    (hm : ∀ l, 0 < m l) {v : ∀ l, Fin (m l + 1) → Fin T.triangulation.numVertices}
    (hv : ∀ l, Injective (v l))
    (hedge : ∀ l (a : Fin (m l)), ∃ s ∈ sides w,
      ({π s.1, π s.2} : Finset _) = {v l a.castSucc, v l a.succ})
    (hspine : ∀ s ∈ sides w, (∃ l, ∃ a : Fin (m l),
        ({π s.1, π s.2} : Finset _) = {v l a.castSucc, v l a.succ}) ∨
      T.triangulation.simplex {π s.1, π s.2} ⊆ rimPoints κ cen rad)
    {α : Fin N' → ℝ → S.carrier}
    (hαv : ∀ l, IsPathCurve (L := T.triangulation.complex) T.triangulation.toHomeomorph (v l) (α l))
    {o : S.carrier} {e' : Fin N' → S.carrier} (hα : ∀ l, IsLowerArc κ cen rad o (e' l) (α l))
    (ho : κ o = 1) (he' : ∀ l, e' l ∈ rimPoints κ cen rad) {a : Fin N' → ℝ}
    (ha : ∀ l, κ (e' l) = a l) {l₀ l₁ : Fin N'} (ha₀ : a l₀ < 1) (hleft : a l₁ < a l₀)
    (happ : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, α l₁ s ≠ α l₀ t)
    (hbranch : ∀ l, l ≠ l₀ → l ≠ l₁ → a l ∈ Ioo (a l₀) 1 ∧ ∃ t ∈ Ico (0 : ℝ) 1,
      MapsTo (α l) (Icc 0 t) (α l₀ '' Icc 0 1) ∧ ∀ s ∈ Ioo t 1, α l s ∉ α l₀ '' Icc 0 1)
    {n : ℕ} (hn : 0 < n) {z : Fin n → V} (hz : Injective z)
    (hzw : ∀ l, z l ∉ rimImage (ρ ∘ π) w)
    (hflip : IsFlipStable Q (rimImage (ρ ∘ π) w)) (hmerge : IsMergeStable Q (rimImage (ρ ∘ π) w))
    (hQ : Q T ρ) : HasSlidChord Q T ρ π w κ cen rad o e' v α l₀ z := by
  have : T2Space S.carrier := (hκ.continuous.isClosedEmbedding hκ.injective).isEmbedding.t2Space
  have hb : ∀ l : {l : Fin N' // l ≠ l₀ ∧ l ≠ l₁}, ∃ t ∈ Ico (0 : ℝ) 1,
      MapsTo (α l) (Icc 0 t) (α l₀ '' Icc 0 1) ∧ ∀ s ∈ Ioo t 1, α l s ∉ α l₀ '' Icc 0 1 :=
    fun l => (hbranch l l.2.1 l.2.2).2
  choose t ht hin hout using hb
  refine hasSlidChord_of_crosscut hF hFi hFd hρ hd hπ hD hturn hone hrim hm hv hedge hspine hαv hα
    (mem_rimPoints_of_eq_one ho) he' (fun q χ hq hcell hχ hsub => ?_) hn hz hzw hflip hmerge hQ
  refine hκ.exists_crosscut_between hd hπ hcell hq hχ hturn (hm l₀) (hv l₀) (hedge l₀) (hαv l₀)
    (hα l₀) ho (ha l₀) hleft ha₀ (he' l₀) (ha l₁) (he' l₁) (hα l₁) happ
    (reachRight_image_Ioo ht (fun l => (hα l.1).continuousOn)
      (fun l s hs => ⟨((hα l.1).inner s ⟨(ht l).1.trans_lt hs.1, hs.2⟩).1,
        ((hα l.1).inner s ⟨(ht l).1.trans_lt hs.1, hs.2⟩).2, hout l s hs⟩)
      (fun l => ⟨(hα l.1).right ▸ he' l.1, (hα l.1).right ▸ ha l.1⟩)
      fun l => (hbranch l l.2.1 l.2.2).1)
    (hsub.trans ?_)
  refine union_subset (fun _ h => Or.inl (Or.inl h)) (iUnion_subset fun l => ?_)
  rintro _ ⟨s, hs, rfl⟩
  by_cases hl : l = l₀
  · rw [hl]
    exact Or.inl (Or.inr (mem_image_of_mem _ hs))
  by_cases hl₁ : l = l₁
  · rw [hl₁]
    exact Or.inr ⟨_, Or.inl rfl, mem_image_of_mem _ hs⟩
  rcases le_or_gt s (t ⟨l, hl, hl₁⟩) with h | h
  · exact Or.inl (Or.inr (hin ⟨l, hl, hl₁⟩ ⟨hs.1, h⟩))
  rcases hs.2.eq_or_lt with rfl | h₁
  · exact Or.inl (Or.inl ((hα l).right.symm ▸ he' l))
  · exact Or.inr ⟨_, Or.inr ⟨⟨l, hl, hl₁⟩, rfl⟩, s, ⟨h, h₁⟩, rfl⟩

end ShortProofs.TuraevViroExtended
