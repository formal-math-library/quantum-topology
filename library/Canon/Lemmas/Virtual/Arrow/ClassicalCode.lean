/-
The Gauss code of the classical crossings of a picture with virtual crossings, and its moves.
-/
import Canon.Lemmas.Virtual.Arrow.PDFaces
import Canon.Lemmas.Virtual.Arrow.PDGauss
import Canon.Lemmas.Virtual.Arrow.VirtualKill
import Mathlib.Data.Finset.Sort

/-!
# The Gauss code of the classical crossings

For a picture with virtual crossings, that is an oriented code with a mark at each crossing, the
passages of the virtual crossings are taken out of the Gauss code.  What is left is a Gauss code on
the classical crossings.  A relabelling that respects the marks, the directions and, at classical
crossings, over and under, renames it; a virtual or mixed move leaves it as it is; the classical
moves become a kink, a bigon and a triangle.

* `Reidemeister.GaussCode.classicalCode`: the code on the classical crossings.
* `Reidemeister.embeds_classicalCode_of_erase`: a relabelled erasure.
* `Reidemeister.classicalCode_flip_invisible`: a triangle with two virtual crossings.
* `Reidemeister.classicalCode_flip`: a triangle of classical crossings.
* `Reidemeister.isKink_classicalCode`, `Reidemeister.exists_isBigon_classicalCode`: curls and
  bigons.
-/

namespace Reidemeister

open Diagram

namespace GaussCode

variable {C C₀ C₁ : Type*}

section Killed

variable [DecidableEq C]

/-- The passages of a removed crossing are fixed. -/
theorem killList_nxt_self (G : GaussCode C) {cs : List C} {c : C} (hc : c ∈ cs) (b : Bool) :
    (G.killList cs).nxt (c, b) = (c, b) := by
  induction cs with
  | nil => simp at hc
  | cons z l ih =>
    rw [killList_cons]
    by_cases hz : c = z
    · rw [hz]
      exact kill_nxt_self _ _ _
    · have h := ih (by simpa [hz] using hc)
      show skipPoint (skipPoint (G.killList l).nxt (z, false)) (z, true) (c, b) = (c, b)
      have h' : skipPoint (G.killList l).nxt (z, false) (c, b) = (c, b) := by
        rw [skipPoint_apply_of_ne _ (by rw [h]; simp [hz]) (by simp [hz]), h]
      rw [skipPoint_apply_of_ne _ (by rw [h']; simp [hz]) (by simp [hz]), h']

/-- The successor of a passage lies at a removed crossing only if the passage does. -/
theorem killList_nxt_fst_mem_iff (G : GaussCode C) (cs : List C) (p : C × Bool) :
    ((G.killList cs).nxt p).1 ∈ cs ↔ p.1 ∈ cs := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hfix : (G.killList cs).nxt ((G.killList cs).nxt p) = (G.killList cs).nxt p :=
      G.killList_nxt_self h _
    rwa [(G.killList cs).nxt.injective hfix] at h
  · have hfix : (G.killList cs).nxt p = p := G.killList_nxt_self h _
    rwa [hfix]

end Killed

/-- Two codes embedded in one code, one through the other. -/
theorem Embeds.of_embeds {A : GaussCode C₀} {B : GaussCode C₁} {K : GaussCode C} {g : C₀ → C₁}
    {ι : C₁ → C} (hA : A.Embeds K (ι ∘ g)) (hB : B.Embeds K ι) : A.Embeds B g := by
  refine ⟨hA.1.of_comp, fun p => ?_, fun c => ?_, hA.2.2.2.trans hB.2.2.2.symm⟩
  · have h := (hB.2.1 (g p.1, p.2)).symm.trans (hA.2.1 p)
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
    exact Prod.ext (hB.1 h₁) h₂
  · rw [← hA.2.2.1 c, ← hB.2.2.1 (g c)]
    rfl

/-- An embedding onto all crossings is a renaming. -/
theorem Embeds.eq_map {A : GaussCode C₀} {B : GaussCode C₁} {g : C₀ → C₁} (h : A.Embeds B g)
    (hg : Function.Surjective g) : ∃ e : C₀ ≃ C₁, B = A.map e := by
  refine ⟨Equiv.ofBijective g ⟨h.1, hg⟩, GaussCode.ext (Equiv.ext fun p => ?_) (funext fun c => ?_)
    h.2.2.2.symm⟩
  · obtain ⟨x, hx⟩ := hg p.1
    have hp : p = (g x, p.2) := Prod.ext hx.symm rfl
    rw [hp, h.2.1 (x, p.2), map_nxt]
    have hs : (Equiv.ofBijective g ⟨h.1, hg⟩).symm (g x) = x :=
      (Equiv.ofBijective g ⟨h.1, hg⟩).symm_apply_apply x
    simp only [hs]
    rfl
  · obtain ⟨x, rfl⟩ := hg c
    rw [h.2.2.1 x, map_sgn]
    exact congrArg A.sgn ((Equiv.ofBijective g ⟨h.1, hg⟩).symm_apply_apply x).symm

variable [Fintype C] [DecidableEq C]

/-- The virtual crossings, in some order. -/
noncomputable def virtualList (V : C → Bool) : List C :=
  (Finset.univ.filter fun c => V c = true).toList

omit [DecidableEq C] in
/-- The list of virtual crossings has them all. -/
theorem mem_virtualList {V : C → Bool} {c : C} : c ∈ virtualList V ↔ V c = true := by
  simp [virtualList]

/-- The Gauss code of the classical crossings: the passages of the virtual ones are taken out, and
a component without classical crossings becomes a component without crossings. -/
noncomputable def classicalCode (G : GaussCode C) (V : C → Bool) :
    GaussCode {c : C // V c = false} where
  nxt :=
    (Equiv.prodSubtypeFstEquivSubtypeProd (p := fun c => V c = false) (β := Bool)).symm.trans
      (((G.killList (virtualList V)).nxt.subtypePerm (p := fun q => V q.1 = false) fun q => by
        have h := G.killList_nxt_fst_mem_iff (virtualList V) q
        rw [mem_virtualList, mem_virtualList] at h
        simpa only [Bool.not_eq_true] using not_congr h).trans
      (Equiv.prodSubtypeFstEquivSubtypeProd (p := fun c => V c = false) (β := Bool)))
  sgn c := G.sgn c.1
  loops := (G.killList (virtualList V)).loops

/-- The code of the classical crossings is the code without the virtual ones. -/
theorem classicalCode_embeds (G : GaussCode C) (V : C → Bool) :
    (G.classicalCode V).Embeds (G.killList (virtualList V)) Subtype.val :=
  ⟨Subtype.val_injective, fun _ => rfl, fun c => by rw [killList_sgn]; rfl, rfl⟩

/-- Classical passages that follow each other still do so. -/
theorem classicalCode_nxt_of_nxt {G : GaussCode C} {V : C → Bool}
    {x y : {c : C // V c = false}} {b b' : Bool} (h : G.nxt (x.1, b) = (y.1, b')) :
    (G.classicalCode V).nxt (x, b) = (y, b') := by
  have hx : x.1 ∉ virtualList V := by simp [mem_virtualList, x.2]
  have hy : y.1 ∉ virtualList V := by simp [mem_virtualList, y.2]
  have h1 := (classicalCode_embeds G V).2.1 (x, b)
  rw [killList_nxt_of_notMem h hx hy] at h1
  obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h1
  exact Prod.ext (Subtype.val_injective h₁.symm) h₂.symm

variable [Fintype C₀] [DecidableEq C₀]

/-- A map of passages over an injection `f` of crossings that carries the successor of `G₀` to
that of `G` without the crossings outside the range of `f`, and is the plain renaming at
classical crossings, gives an embedding of the codes of the classical crossings. -/
theorem classicalCode_of_passageMap {G₀ : GaussCode C₀} {G : GaussCode C} {V₀ : C₀ → Bool}
    {V : C → Bool} {f : C₀ → C} (hf : Function.Injective f) (hV : ∀ x, V (f x) = V₀ x)
    {cs : List C} (hnd : cs.Nodup) (hcs : ∀ b, b ∈ cs ↔ ∀ x, f x ≠ b)
    {ψ : C₀ × Bool → C × Bool} (hψ : Function.Injective ψ) (hψ₁ : ∀ p, (ψ p).1 = f p.1)
    (hψ₂ : ∀ x b, V₀ x = false → ψ (x, b) = (f x, b))
    (hnxt : ∀ p, (G.killList cs).nxt (ψ p) = ψ (G₀.nxt p))
    (hloops : G₀.loops = (G.killList cs).loops)
    (hsgn : ∀ x, V₀ x = false → G.sgn (f x) = G₀.sgn x)
    {cs' : List {c : C // V c = false}} (hnd' : cs'.Nodup)
    (hcs' : ∀ x, x ∈ cs' ↔ x.1 ∈ cs) :
    (G₀.classicalCode V₀).Embeds ((G.classicalCode V).killList cs')
      fun x => ⟨f x.1, (hV x.1).trans x.2⟩ := by
  set L₀ := virtualList V₀ with hL₀
  set L := virtualList V with hL
  have hndL₀ : L₀.Nodup := Finset.nodup_toList _
  have hndL : L.Nodup := Finset.nodup_toList _
  have hnd₁ : (L₀.map f ++ cs).Nodup := by
    refine List.nodup_append.2 ⟨hndL₀.map hf, hnd, fun b hb b' hb' hbb => ?_⟩
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 hb
    exact (hcs b').1 hb' x hbb
  have hnd₂ : (cs'.map Subtype.val ++ L).Nodup := by
    refine List.nodup_append.2 ⟨hnd'.map Subtype.val_injective, hndL, fun b hb b' hb' hbb => ?_⟩
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 hb
    rw [hL, mem_virtualList, ← hbb, x.2] at hb'
    exact Bool.false_ne_true hb'
  have hmem : ∀ b, b ∈ L₀.map f ++ cs ↔ b ∈ cs'.map Subtype.val ++ L := by
    intro b
    simp only [List.mem_append, List.mem_map, hL₀, hL, mem_virtualList, Subtype.exists]
    constructor
    · rintro (⟨x, hx, rfl⟩ | hb)
      · exact Or.inr ((hV x).trans hx)
      · cases hVb : V b
        · exact Or.inl ⟨b, hVb, (hcs' ⟨b, hVb⟩).2 hb, rfl⟩
        · exact Or.inr rfl
    · rintro (⟨c, hc, hm, rfl⟩ | hb)
      · exact Or.inr ((hcs' ⟨c, hc⟩).1 hm)
      · by_cases hb' : b ∈ cs
        · exact Or.inr hb'
        · obtain ⟨x, hx⟩ : ∃ x, f x = b := by
            by_contra hne
            exact hb' ((hcs b).2 fun x hx => hne ⟨x, hx⟩)
          exact Or.inl ⟨x, by rw [← hV, hx, hb], hx⟩
  have hK : G.killList (L₀.map f ++ cs) = G.killList (cs'.map Subtype.val ++ L) :=
    G.killList_perm ((List.perm_ext_iff_of_nodup hnd₁ hnd₂).2 hmem) hnd₁
  have hB : ((G.classicalCode V).killList cs').Embeds (G.killList (L₀.map f ++ cs))
      Subtype.val := by
    rw [hK, killList_append]
    exact (classicalCode_embeds G V).killList cs'
  have hA : (G₀.classicalCode V₀).Embeds (G.killList (L₀.map f ++ cs)) (f ∘ Subtype.val) := by
    rw [killList_append]
    have hperm : (passagesOf (L₀.map f)).Perm ((passagesOf L₀).map ψ) := by
      refine (List.perm_ext_iff_of_nodup (nodup_passagesOf (hndL₀.map hf))
        ((nodup_passagesOf hndL₀).map hψ)).2 fun q => ?_
      rw [mem_passagesOf, List.mem_map, List.mem_map]
      constructor
      · rintro ⟨x, hx, hxq⟩
        have hne : (ψ (x, false)).2 ≠ (ψ (x, true)).2 := fun h => by
          have := hψ (Prod.ext ((hψ₁ (x, false)).trans (hψ₁ (x, true)).symm) h)
          simp at this
        have h2 : q.2 = (ψ (x, false)).2 ∨ q.2 = (ψ (x, true)).2 := by
          revert hne
          cases q.2 <;> cases (ψ (x, false)).2 <;> cases (ψ (x, true)).2 <;> simp
        rcases h2 with h | h
        · exact ⟨(x, false), mem_passagesOf.2 hx, Prod.ext ((hψ₁ _).trans hxq) h.symm⟩
        · exact ⟨(x, true), mem_passagesOf.2 hx, Prod.ext ((hψ₁ _).trans hxq) h.symm⟩
      · rintro ⟨p, hp, rfl⟩
        exact ⟨p.1, mem_passagesOf.1 hp, (hψ₁ p).symm⟩
    obtain ⟨e1, e2⟩ := skipList_perm (G.killList cs).nxt hperm
      (nodup_passagesOf (hndL₀.map hf))
    obtain ⟨m1, m2⟩ := skipList_map hψ hnxt (passagesOf L₀)
    refine ⟨hf.comp Subtype.val_injective, fun p => ?_, fun x => ?_, ?_⟩
    · obtain ⟨x, b⟩ := p
      have h0 := (classicalCode_embeds G₀ V₀).2.1 (x, b)
      rw [killList_nxt, ← hL₀] at h0
      rw [killList_nxt, e1]
      show skipList _ _ (f x.1, b) = _
      rw [← hψ₂ x.1 b x.2, m1, h0]
      exact hψ₂ _ _ ((G₀.classicalCode V₀).nxt (x, b)).1.2
    · rw [killList_sgn, killList_sgn]
      exact hsgn x.1 x.2
    · show (G₀.killList L₀).loops = _
      rw [killList_loops, killList_loops, e2, m2, hloops]
  exact GaussCode.Embeds.of_embeds (ι := Subtype.val)
    (g := fun x : {x // V₀ x = false} => (⟨f x.1, (hV x.1).trans x.2⟩ : {c // V c = false})) hA hB

/-- The same, when all crossings outside the range of `f` are virtual: a renaming. -/
theorem classicalCode_eq_map_of_passageMap {G₀ : GaussCode C₀} {G : GaussCode C} {V₀ : C₀ → Bool}
    {V : C → Bool} {f : C₀ → C} (hf : Function.Injective f) (hV : ∀ x, V (f x) = V₀ x)
    {cs : List C} (hnd : cs.Nodup) (hcs : ∀ b, b ∈ cs ↔ ∀ x, f x ≠ b)
    (hvirt : ∀ b ∈ cs, V b = true)
    {ψ : C₀ × Bool → C × Bool} (hψ : Function.Injective ψ) (hψ₁ : ∀ p, (ψ p).1 = f p.1)
    (hψ₂ : ∀ x b, V₀ x = false → ψ (x, b) = (f x, b))
    (hnxt : ∀ p, (G.killList cs).nxt (ψ p) = ψ (G₀.nxt p))
    (hloops : G₀.loops = (G.killList cs).loops)
    (hsgn : ∀ x, V₀ x = false → G.sgn (f x) = G₀.sgn x) :
    ∃ e, G.classicalCode V = (G₀.classicalCode V₀).map e := by
  refine (classicalCode_of_passageMap hf hV hnd hcs hψ hψ₁ hψ₂ hnxt hloops hsgn
    (cs' := []) List.nodup_nil fun x => ?_).eq_map fun y => ?_
  · exact iff_of_false List.not_mem_nil fun h => absurd x.2 (by simp [hvirt _ h])
  · obtain ⟨x, hx⟩ : ∃ x, f x = y.1 := by
      by_contra hne
      exact absurd y.2 (by simp [hvirt _ ((hcs y.1).2 fun x hx => hne ⟨x, hx⟩)])
    exact ⟨⟨x, by rw [← hV, hx, y.2]⟩, Subtype.ext hx⟩

/-- Exchanging passages on three sides without virtual crossings commutes with taking the virtual
crossings out. -/
theorem classicalCode_triangleFlip (G : GaussCode C) (V : C → Bool)
    (x y z : {c : C // V c = false}) :
    GaussCode.classicalCode { G with
        nxt := triangleSwap x.1 y.1 z.1 * G.nxt * (triangleSwap x.1 y.1 z.1)⁻¹ } V =
      { G.classicalCode V with
        nxt := triangleSwap x y z * (G.classicalCode V).nxt * (triangleSwap x y z)⁻¹ } := by
  set t := triangleSwap x.1 y.1 z.1 with ht
  set ts := triangleSwap x y z with hts
  set G' : GaussCode C := { G with nxt := t * G.nxt * t⁻¹ } with hG'
  have hval : Function.Injective
      (Prod.map Subtype.val id : {c : C // V c = false} × Bool → C × Bool) :=
    Subtype.val_injective.prodMap Function.injective_id
  have htval : ∀ q, t (Prod.map Subtype.val id q) = Prod.map Subtype.val id (ts q) := by
    intro q
    simp only [ht, hts, triangleSwap, Equiv.Perm.mul_apply, ← hval.swap_apply, Prod.map_apply, id]
  have hfix : (passagesOf (virtualList V)).map t = passagesOf (virtualList V) := by
    refine (List.map_congr_left fun q hq => ?_).trans (List.map_id _)
    rw [mem_passagesOf, mem_virtualList] at hq
    have hne : ∀ (u : {c : C // V c = false}) (b : Bool), q ≠ (u.1, b) := fun u b h => by
      rw [h, u.2] at hq
      exact Bool.false_ne_true hq
    simp [ht, triangleSwap, Equiv.swap_apply_of_ne_of_ne, hne]
  obtain ⟨m1, m2⟩ := skipList_map t.injective (σ₀ := G.nxt) (σ := G'.nxt)
    (fun q => by simp [hG']) (passagesOf (virtualList V))
  rw [hfix] at m1 m2
  refine GaussCode.ext (Equiv.ext fun q => hval ?_) rfl ?_
  · have h1 := (classicalCode_embeds G' V).2.1 q
    have h2 := (classicalCode_embeds G V).2.1 (ts⁻¹ q)
    rw [killList_nxt] at h1 h2
    refine h1.symm.trans ?_
    have hq : t (Prod.map Subtype.val id (ts⁻¹ q)) = (q.1.1, q.2) := by
      rw [htval, Equiv.Perm.inv_def, Equiv.apply_symm_apply]
      rfl
    rw [← hq, m1]
    show t (skipList G.nxt _ ((ts⁻¹ q).1.1, (ts⁻¹ q).2)) = _
    rw [h2]
    exact htval _
  · show (G'.killList _).loops = (G.killList _).loops
    rw [killList_loops, killList_loops, m2]

end GaussCode

/-! ### Relabelled pictures -/

section Picture

variable {P Q : PD} {o : P.Orientation} {q : Q.Orientation} {f : P.Crossing → Q.Crossing}
  {r : P.Crossing → ZMod 4}

/-- Where a relabelling `f`, `r` of darts sends a passage. -/
def relabelPassage (o : P.Orientation) (f : P.Crossing → Q.Crossing) (r : P.Crossing → ZMod 4)
    (p : P.Crossing × Bool) : Q.Crossing × Bool :=
  pdPassage Q (f (pdOutDart P o p).1, (pdOutDart P o p).2 + r (pdOutDart P o p).1)

/-- A relabelling of darts sends the passage of a dart to that of its image. -/
theorem relabelPassage_pdPassage (d : P.Dart) :
    relabelPassage o f r (pdPassage P d) = pdPassage Q (f d.1, d.2 + r d.1) := by
  cases hd : o.out d
  · have h' : o.out (P.opp d) = true := by rw [o.out_opp, hd]; rfl
    rw [← pdPassage_opp' P d, relabelPassage, pdOutDart_pdPassage P o _ h']
    show pdPassage Q (f d.1, d.2 + 2 + r d.1) = _
    rw [show d.2 + 2 + r d.1 = d.2 + r d.1 + 2 by ring]
    exact pdPassage_opp' Q (f d.1, d.2 + r d.1)
  · rw [relabelPassage, pdOutDart_pdPassage P o _ hd]

/-- The crossing of the image of a passage. -/
theorem relabelPassage_fst (p : P.Crossing × Bool) : (relabelPassage o f r p).1 = f p.1 := by
  have h : (pdOutDart P o p).1 = p.1 := congrArg Prod.fst (pdPassage_pdOutDart P o p)
  show f (pdOutDart P o p).1 = f p.1
  rw [h]

/-- Where over and under are kept, a passage keeps its level. -/
theorem relabelPassage_of_isOver {x : P.Crossing}
    (h : ∀ i, Q.isOver (f x, i + r x) = P.isOver (x, i)) (b : Bool) :
    relabelPassage o f r (x, b) = (f x, b) := by
  obtain ⟨⟨y, i⟩, hd⟩ : ∃ d : P.Dart, pdPassage P d = (x, b) :=
    ⟨pdOutDart P o (x, b), pdPassage_pdOutDart P o (x, b)⟩
  obtain ⟨hy, hb⟩ := Prod.ext_iff.1 hd
  have hy' : y = x := hy
  subst hy'
  rw [← hd, relabelPassage_pdPassage]
  exact Prod.ext rfl ((h i).trans hb)

/-- Different passages go to different passages. -/
theorem relabelPassage_injective (hf : Function.Injective f) :
    Function.Injective (relabelPassage o f r : P.Crossing × Bool → Q.Crossing × Bool) := by
  intro p p' h
  have hx : p.1 = p'.1 := hf (by
    rw [← relabelPassage_fst (o := o) (f := f) (r := r) p, h, relabelPassage_fst])
  obtain ⟨⟨x, i⟩, hd⟩ : ∃ d : P.Dart, pdPassage P d = p :=
    ⟨pdOutDart P o p, pdPassage_pdOutDart P o p⟩
  obtain ⟨⟨x', j⟩, hd'⟩ : ∃ d : P.Dart, pdPassage P d = p' :=
    ⟨pdOutDart P o p', pdPassage_pdOutDart P o p'⟩
  subst hd hd'
  have hx' : x = x' := hx
  subst hx'
  rw [relabelPassage_pdPassage, relabelPassage_pdPassage] at h
  have key : ∀ (i j t : ZMod 4) (w w' : Bool),
      (decide (i + t = 1 ∨ i + t = 3) == w') = (decide (j + t = 1 ∨ j + t = 3) == w') →
        (decide (i = 1 ∨ i = 3) == w) = (decide (j = 1 ∨ j = 3) == w) := by decide
  have h2 : Q.isOver (f x, i + r x) = Q.isOver (f x, j + r x) := congrArg Prod.snd h
  rw [Q.isOver_eq, Q.isOver_eq] at h2
  refine Prod.ext rfl ?_
  show P.isOver (x, i) = P.isOver (x, j)
  rw [P.isOver_eq, P.isOver_eq]
  exact key i j (r x) _ _ h2

/-- The sign of the Gauss code at a crossing, read from any dart and the next one. -/
theorem gaussOfPD_sgn_eq (P : PD) (o : P.Orientation) (c : P.Crossing) (i : ZMod 4) :
    (gaussOfPD P o).sgn c = ((o.out (c, i) == o.out (c, i + 1)) != P.isOver (c, i + 1)) := by
  have key : ∀ (w x₀ x₁ : Bool) (t : ZMod 4),
      ((localOut x₀ x₁ t == localOut x₀ x₁ (t + 1)) != (decide (t + 1 = 1 ∨ t + 1 = 3) == w)) =
        ((x₀ == x₁) != w) := by decide
  rw [out_eq_localOut P o c i, out_eq_localOut P o c (i + 1), P.isOver_eq, gaussOfPD_sgn]
  exact (key _ _ _ i).symm

/-- A relabelling that keeps directions and levels at a crossing keeps its sign. -/
theorem gaussOfPD_sgn_relabel {x : P.Crossing}
    (hover : ∀ i, Q.isOver (f x, i + r x) = P.isOver (x, i))
    (hdir : ∀ i, q.out (f x, i + r x) = o.out (x, i)) :
    (gaussOfPD Q q).sgn (f x) = (gaussOfPD P o).sgn x := by
  rw [gaussOfPD_sgn_eq Q q (f x) (r x), gaussOfPD_sgn_eq P o x 0]
  have e₀ : r x = 0 + r x := (zero_add _).symm
  have e₁ : r x + 1 = 1 + r x := add_comm _ _
  rw [show q.out (f x, r x) = q.out (f x, 0 + r x) by rw [← e₀], e₁, hdir, hdir, hover,
    zero_add]

/-- The successor after a relabelled erasure. -/
theorem killList_nxt_relabelPassage {cs : List Q.Crossing}
    (hedge : ∀ x i, Q.straightened cs (f x, i + r x) =
      (f (P.edge (x, i)).1, (P.edge (x, i)).2 + r (P.edge (x, i)).1))
    (hdir : ∀ x i, q.out (f x, i + r x) = o.out (x, i)) (p : P.Crossing × Bool) :
    ((gaussOfPD Q q).killList cs).nxt (relabelPassage o f r p) =
      relabelPassage o f r ((gaussOfPD P o).nxt p) := by
  obtain ⟨d, hd, rfl⟩ : ∃ d : P.Dart, o.out d = true ∧ pdPassage P d = p :=
    ⟨pdOutDart P o p, out_pdOutDart P o p, pdPassage_pdOutDart P o p⟩
  rw [gaussOfPD_nxt_pdPassage P o d hd, relabelPassage_pdPassage, relabelPassage_pdPassage,
    killList_nxt_pdPassage Q q cs _ ((hdir d.1 d.2).trans hd), hedge]

variable {V : P.Crossing → Bool} {W : Q.Crossing → Bool}

/-- The picture `P` is `Q` with the crossings `cs` erased, up to a relabelling that keeps marks,
directions and, at classical crossings, levels: the code of the classical crossings of `P` is that
of `Q` without the classical crossings among `cs`. -/
theorem embeds_classicalCode_of_erase {cs : List Q.Crossing} (hnd : cs.Nodup)
    (hf : Function.Injective f) (hcs : ∀ b, b ∈ cs ↔ ∀ x, f x ≠ b)
    (hloops : P.loops = Q.loops + Q.closedStrands cs)
    (hedge : ∀ x i, Q.straightened cs (f x, i + r x) =
      (f (P.edge (x, i)).1, (P.edge (x, i)).2 + r (P.edge (x, i)).1))
    (hV : ∀ x, W (f x) = V x)
    (hover : ∀ x i, V x = false → Q.isOver (f x, i + r x) = P.isOver (x, i))
    (hdir : ∀ x i, q.out (f x, i + r x) = o.out (x, i))
    {cs' : List {c : Q.Crossing // W c = false}} (hnd' : cs'.Nodup)
    (hcs' : ∀ x, x ∈ cs' ↔ x.1 ∈ cs) :
    ((gaussOfPD P o).classicalCode V).Embeds (((gaussOfPD Q q).classicalCode W).killList cs')
      fun x => ⟨f x.1, (hV x.1).trans x.2⟩ :=
  GaussCode.classicalCode_of_passageMap hf hV hnd hcs (relabelPassage_injective hf)
    relabelPassage_fst (fun x b hx => relabelPassage_of_isOver (fun i => hover x i hx) b)
    (killList_nxt_relabelPassage hedge hdir)
    (by rw [gaussOfPD_loops, hloops, loops_add_closedStrands Q q])
    (fun x hx => gaussOfPD_sgn_relabel (fun i => hover x i hx) (hdir x)) hnd' hcs'

/-- The same when only virtual crossings are erased, for instance none: a renaming. -/
theorem classicalCode_eq_map_of_erase {cs : List Q.Crossing} (hnd : cs.Nodup)
    (hvirt : ∀ b ∈ cs, W b = true)
    (hf : Function.Injective f) (hcs : ∀ b, b ∈ cs ↔ ∀ x, f x ≠ b)
    (hloops : P.loops = Q.loops + Q.closedStrands cs)
    (hedge : ∀ x i, Q.straightened cs (f x, i + r x) =
      (f (P.edge (x, i)).1, (P.edge (x, i)).2 + r (P.edge (x, i)).1))
    (hV : ∀ x, W (f x) = V x)
    (hover : ∀ x i, V x = false → Q.isOver (f x, i + r x) = P.isOver (x, i))
    (hdir : ∀ x i, q.out (f x, i + r x) = o.out (x, i)) :
    ∃ e, (gaussOfPD Q q).classicalCode W = ((gaussOfPD P o).classicalCode V).map e :=
  GaussCode.classicalCode_eq_map_of_passageMap hf hV hnd hcs hvirt (relabelPassage_injective hf)
    relabelPassage_fst (fun x b hx => relabelPassage_of_isOver (fun i => hover x i hx) b)
    (killList_nxt_relabelPassage hedge hdir)
    (by rw [gaussOfPD_loops, hloops, loops_add_closedStrands Q q])
    (fun x hx => gaussOfPD_sgn_relabel (fun i => hover x i hx) (hdir x))

/-! ### Triangles -/

/-- The exchange of passages on the three sides of a triangle. -/
def sideSwap (P : PD) (a b c : P.Dart) : Equiv.Perm (P.Crossing × Bool) :=
  Equiv.swap (pdPassage P (P.rot a)) (pdPassage P b) *
    Equiv.swap (pdPassage P (P.rot b)) (pdPassage P c) *
    Equiv.swap (pdPassage P (P.rot c)) (pdPassage P a)

/-- The six passages at the corners of a triangle are different. -/
theorem nodup_sidePassages {a b c : P.Dart} (hab : a.1 ≠ b.1) (hbc : b.1 ≠ c.1)
    (hac : a.1 ≠ c.1) :
    [pdPassage P (P.rot a), pdPassage P b, pdPassage P (P.rot b), pdPassage P c,
      pdPassage P (P.rot c), pdPassage P a].Nodup := by
  have hr : ∀ d : P.Dart, pdPassage P (P.rot d) = (d.1, !P.isOver d) := fun d =>
    Prod.ext rfl (P.isOver_rot d.1 d.2)
  rw [hr, hr, hr]
  simp [pdPassage, hab, hbc, hac, hab.symm, hac.symm]

/-- Naming the sides from another corner gives the same exchange. -/
theorem sideSwap_rotate {a b c : P.Dart} (hab : a.1 ≠ b.1) (hbc : b.1 ≠ c.1) (hac : a.1 ≠ c.1) :
    sideSwap P b c a = sideSwap P a b c := by
  have h := nodup_sidePassages (P := P) hab hbc hac
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  obtain ⟨⟨n12, n13, n14, n15, n16⟩, ⟨n23, n24, n25, n26⟩, ⟨n34, n35, n36⟩, ⟨n45, n46⟩, n56, -⟩ :=
    h
  have h₁ : Commute (Equiv.swap (pdPassage P (P.rot a)) (pdPassage P b))
      (Equiv.swap (pdPassage P (P.rot b)) (pdPassage P c)) :=
    (Equiv.Perm.disjoint_swap_swap (by simp [n12, n13, n14, n23, n24, n34])).commute
  have h₂ : Commute (Equiv.swap (pdPassage P (P.rot a)) (pdPassage P b))
      (Equiv.swap (pdPassage P (P.rot c)) (pdPassage P a)) :=
    (Equiv.Perm.disjoint_swap_swap (by simp [n12, n15, n16, n25, n26, n56])).commute
  rw [sideSwap, sideSwap, ← (h₁.mul_right h₂).eq, mul_assoc]

/-- A strand moved across a triangle, on the Gauss code: the passages are exchanged. -/
theorem classicalCode_eq_map_of_flip {a b c : P.Dart} (hab : a.1 ≠ b.1) (hbc : b.1 ≠ c.1)
    (hac : a.1 ≠ c.1) (h₁ : P.edge (P.rot a) = b) (h₂ : P.edge (P.rot b) = c)
    (h₃ : P.edge (P.rot c) = a) (e : P.Crossing ≃ Q.Crossing) (hloops : P.loops = Q.loops)
    (hedge : ∀ x i, Q.edge (e x, i + r x) =
      (e (P.flipEdge a b c (x, i)).1,
        (P.flipEdge a b c (x, i)).2 + r (P.flipEdge a b c (x, i)).1))
    (hV : ∀ x, W (e x) = V x)
    (hover : ∀ x i, V x = false → Q.isOver (e x, i + r x) = P.isOver (x, i))
    (hdir : ∀ x i, q.out (e x, i + r x) = o.out (x, i)) :
    ∃ e', (gaussOfPD Q q).classicalCode W = (GaussCode.classicalCode { gaussOfPD P o with
      nxt := sideSwap P a b c * (gaussOfPD P o).nxt * (sideSwap P a b c)⁻¹ } V).map e' := by
  refine GaussCode.classicalCode_eq_map_of_passageMap (f := e) e.injective hV (cs := [])
    List.nodup_nil
    (fun b' => iff_of_false List.not_mem_nil fun h => h (e.symm b') (e.apply_symm_apply b'))
    (fun _ h => absurd h List.not_mem_nil) (relabelPassage_injective (o := o) (r := r) e.injective)
    relabelPassage_fst (fun x b hx => relabelPassage_of_isOver (fun i => hover x i hx) b)
    (fun p => ?_) hloops (fun x hx => gaussOfPD_sgn_relabel (fun i => hover x i hx) (hdir x))
  have hτ : ∀ d, pdPassage P (P.trianglePerm a b c d) = sideSwap P a b c (pdPassage P d) :=
    fun d => pdPassage_trianglePerm P hab hbc hac d
  have hout : ∀ d, o.out (P.trianglePerm a b c d) = o.out d := o.out_trianglePerm h₁ h₂ h₃
  have hflip : ∀ d, P.flipEdge a b c (P.trianglePerm a b c d) =
      P.trianglePerm a b c (P.edge d) := fun d => by
    rw [PD.flipEdge, Equiv.symm_apply_apply]
  generalize P.flipEdge a b c = φ at hedge hflip
  generalize P.trianglePerm a b c = τ at hτ hout hflip
  generalize sideSwap P a b c = s at hτ ⊢
  obtain ⟨d, hd, hp⟩ : ∃ d : P.Dart, o.out d = true ∧ pdPassage P d = s⁻¹ p :=
    ⟨pdOutDart P o _, out_pdOutDart P o _, pdPassage_pdOutDart P o _⟩
  have hp' : p = pdPassage P (τ d) := by
    rw [hτ, hp, Equiv.Perm.inv_def, Equiv.apply_symm_apply]
  have hq : q.out (e (τ d).1, (τ d).2 + r (τ d).1) = true :=
    (hdir _ _).trans ((hout d).trans hd)
  show (gaussOfPD Q q).nxt (relabelPassage o (⇑e) r p) =
    relabelPassage o (⇑e) r (s ((gaussOfPD P o).nxt (s⁻¹ p)))
  rw [← hp, gaussOfPD_nxt_pdPassage P o d hd, ← hτ, hp', relabelPassage_pdPassage,
    relabelPassage_pdPassage, gaussOfPD_nxt_pdPassage Q q _ hq, hedge, hflip]

/-- A triangle with two virtual crossings, or three, is invisible. -/
theorem classicalCode_flip_invisible {a b c : P.Dart} (hab : a.1 ≠ b.1) (hbc : b.1 ≠ c.1)
    (hac : a.1 ≠ c.1) (h₁ : P.edge (P.rot a) = b) (h₂ : P.edge (P.rot b) = c)
    (h₃ : P.edge (P.rot c) = a) (hb : V b.1 = true) (hc : V c.1 = true)
    (e : P.Crossing ≃ Q.Crossing) (hloops : P.loops = Q.loops)
    (hedge : ∀ x i, Q.edge (e x, i + r x) =
      (e (P.flipEdge a b c (x, i)).1,
        (P.flipEdge a b c (x, i)).2 + r (P.flipEdge a b c (x, i)).1))
    (hV : ∀ x, W (e x) = V x)
    (hover : ∀ x i, V x = false → Q.isOver (e x, i + r x) = P.isOver (x, i))
    (hdir : ∀ x i, q.out (e x, i + r x) = o.out (x, i)) :
    ∃ e', (gaussOfPD Q q).classicalCode W = ((gaussOfPD P o).classicalCode V).map e' := by
  obtain ⟨e', he'⟩ := classicalCode_eq_map_of_flip hab hbc hac h₁ h₂ h₃ e hloops hedge hV hover hdir
  refine ⟨e', he'.trans ?_⟩
  have hkill := GaussCode.killList_eq_of_three_swaps (G := gaussOfPD P o)
    (G' := { gaussOfPD P o with
      nxt := sideSwap P a b c * (gaussOfPD P o).nxt * (sideSwap P a b c)⁻¹ })
    (cs := GaussCode.virtualList V) (Finset.nodup_toList _) (nodup_sidePassages hab hbc hac)
    (gaussOfPD_adjacent_of_edge P o h₁) (gaussOfPD_adjacent_of_edge P o h₂)
    (gaussOfPD_adjacent_of_edge P o h₃) (Or.inr (GaussCode.mem_virtualList.2 hb))
    (Or.inl (GaussCode.mem_virtualList.2 hb)) (Or.inl (GaussCode.mem_virtualList.2 hc)) rfl rfl rfl
  congr 1
  refine GaussCode.ext (Equiv.ext fun x => ?_) rfl ((congrArg GaussCode.loops hkill :))
  refine (Subtype.val_injective.prodMap Function.injective_id) ?_
  exact ((GaussCode.classicalCode_embeds _ V).2.1 x).symm.trans
    ((congrArg (fun K : GaussCode P.Crossing => K.nxt (x.1.1, x.2)) hkill).trans
      ((GaussCode.classicalCode_embeds _ V).2.1 x))

/-- At a triangle of classical crossings in three layers, with the top strand through the corner
`a`, the passages form a triangle of the Gauss code. -/
theorem exists_isTriangle_classicalCode {a b c : P.Dart} (hab : a.1 ≠ b.1) (hbc : b.1 ≠ c.1)
    (hac : a.1 ≠ c.1) (h₁ : P.edge (P.rot a) = b) (h₂ : P.edge (P.rot b) = c)
    (h₃ : P.edge (P.rot c) = a) (ha : V a.1 = false) (hb : V b.1 = false) (hc : V c.1 = false)
    (la : P.isOver a = true) (lc : P.isOver c = false) :
    ∃ (x y z : {c // V c = false}) (dT dM dB : Bool),
      ((gaussOfPD P o).classicalCode V).IsTriangle x y z dT dM dB ∧
        sideSwap P a b c = GaussCode.triangleSwap x.1 y.1 z.1 := by
  set G := gaussOfPD P o with hG
  have ra : pdPassage P (P.rot a) = (a.1, false) :=
    Prod.ext rfl ((P.isOver_rot a.1 a.2).trans (congrArg not la))
  have rc : pdPassage P (P.rot c) = (c.1, true) :=
    Prod.ext rfl ((P.isOver_rot c.1 c.2).trans (congrArg not lc))
  have pa : pdPassage P a = (a.1, true) := Prod.ext rfl la
  have pc : pdPassage P c = (c.1, false) := Prod.ext rfl lc
  have rb : pdPassage P (P.rot b) = (b.1, !P.isOver b) := Prod.ext rfl (P.isOver_rot b.1 b.2)
  have oa : o.out a = !o.out (P.rot c) := by rw [← h₃, o.out_edge]
  have ob : o.out b = !o.out (P.rot a) := by rw [← h₁, o.out_edge]
  have oc : o.out c = !o.out (P.rot b) := by rw [← h₂, o.out_edge]
  have sa : G.sgn a.1 = (((!o.out (P.rot c)) == o.out (P.rot a)) != false) := by
    rw [hG, gaussOfPD_sgn_eq P o a.1 a.2]
    show ((o.out a == o.out (P.rot a)) != _) = _
    rw [oa]
    exact congrArg₂ _ rfl ((P.isOver_rot a.1 a.2).trans (congrArg not la))
  have sc : G.sgn c.1 = (((!o.out (P.rot b)) == o.out (P.rot c)) != true) := by
    rw [hG, gaussOfPD_sgn_eq P o c.1 c.2]
    show ((o.out c == o.out (P.rot c)) != _) = _
    rw [oc]
    exact congrArg₂ _ rfl ((P.isOver_rot c.1 c.2).trans (congrArg not lc))
  have sb : G.sgn b.1 = (((!o.out (P.rot a)) == o.out (P.rot b)) != !P.isOver b) := by
    rw [hG, gaussOfPD_sgn_eq P o b.1 b.2]
    show ((o.out b == o.out (P.rot b)) != _) = _
    rw [ob]
    exact congrArg₂ _ rfl (P.isOver_rot b.1 b.2)
  have n₁ := gaussOfPD_nxt_of_edge P o h₁
  have n₂ := gaussOfPD_nxt_of_edge P o h₂
  have n₃ := gaussOfPD_nxt_of_edge P o h₃
  rw [← hG, ra] at n₁
  rw [← hG, rb, pc] at n₂
  rw [← hG, rc, pa] at n₃
  cases lb : P.isOver b
  · have pb : pdPassage P b = (b.1, false) := Prod.ext rfl lb
    rw [lb] at n₂ sb rb
    rw [pb] at n₁
    refine ⟨⟨c.1, hc⟩, ⟨a.1, ha⟩, ⟨b.1, hb⟩, !o.out (P.rot c), o.out (P.rot b),
      !o.out (P.rot a), ⟨fun h => hac (congrArg Subtype.val h).symm,
        fun h => hbc (congrArg Subtype.val h).symm, fun h => hab (congrArg Subtype.val h),
        ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · cases hs : o.out (P.rot c) <;>
        simp only [hs, Bool.not_true, Bool.not_false, if_true, Bool.false_eq_true, if_false]
          at n₃ ⊢ <;> exact GaussCode.classicalCode_nxt_of_nxt n₃
    · cases hs : o.out (P.rot b) <;>
        simp only [hs, Bool.not_false, if_true, Bool.false_eq_true, if_false] at n₂ ⊢ <;>
        exact GaussCode.classicalCode_nxt_of_nxt n₂
    · cases hs : o.out (P.rot a) <;>
        simp only [hs, Bool.not_true, Bool.not_false, if_true, Bool.false_eq_true, if_false]
          at n₁ ⊢ <;> exact GaussCode.classicalCode_nxt_of_nxt n₁
    · show ((G.sgn c.1) != (G.sgn a.1)) = _
      rw [sa, sc]
      cases o.out (P.rot a) <;> cases o.out (P.rot b) <;> cases o.out (P.rot c) <;> rfl
    · show ((G.sgn c.1) != (G.sgn b.1)) = _
      rw [sb, sc]
      cases o.out (P.rot a) <;> cases o.out (P.rot b) <;> cases o.out (P.rot c) <;> rfl
    · rw [sideSwap, ra, pb, rb, pc, rc, pa]
      exact (GaussCode.triangleSwap_eq_bottom_middle_top hac.symm hbc.symm hab).symm
  · have pb : pdPassage P b = (b.1, true) := Prod.ext rfl lb
    rw [lb] at n₂ sb rb
    rw [pb] at n₁
    refine ⟨⟨a.1, ha⟩, ⟨c.1, hc⟩, ⟨b.1, hb⟩, o.out (P.rot c), !o.out (P.rot a),
      o.out (P.rot b), ⟨fun h => hac (congrArg Subtype.val h),
        fun h => hab (congrArg Subtype.val h), fun h => hbc (congrArg Subtype.val h).symm,
        ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · cases hs : o.out (P.rot c) <;>
        simp only [hs, if_true, Bool.false_eq_true, if_false] at n₃ ⊢ <;>
        exact GaussCode.classicalCode_nxt_of_nxt n₃
    · cases hs : o.out (P.rot a) <;>
        simp only [hs, Bool.not_true, Bool.not_false, if_true, Bool.false_eq_true, if_false]
          at n₁ ⊢ <;> exact GaussCode.classicalCode_nxt_of_nxt n₁
    · cases hs : o.out (P.rot b) <;>
        simp only [hs, Bool.not_true, if_true, Bool.false_eq_true, if_false] at n₂ ⊢ <;>
        exact GaussCode.classicalCode_nxt_of_nxt n₂
    · show ((G.sgn a.1) != (G.sgn c.1)) = _
      rw [sa, sc]
      cases o.out (P.rot a) <;> cases o.out (P.rot b) <;> cases o.out (P.rot c) <;> rfl
    · show ((G.sgn a.1) != (G.sgn b.1)) = _
      rw [sa, sb]
      cases o.out (P.rot a) <;> cases o.out (P.rot b) <;> cases o.out (P.rot c) <;> rfl
    · rw [sideSwap, ra, pb, rb, pc, rc, pa]
      exact (GaussCode.triangleSwap_eq_middle_bottom_top hac hab hbc.symm).symm

/-- A strand moved across a triangle of classical crossings in three layers moves the triangle of
the Gauss code. -/
theorem classicalCode_flip {a b c : P.Dart} (hab : a.1 ≠ b.1) (hbc : b.1 ≠ c.1)
    (hac : a.1 ≠ c.1) (h₁ : P.edge (P.rot a) = b) (h₂ : P.edge (P.rot b) = c)
    (h₃ : P.edge (P.rot c) = a) (ha : V a.1 = false) (hb : V b.1 = false) (hc : V c.1 = false)
    (hlayers : ¬ (P.isOver a = P.isOver b ∧ P.isOver b = P.isOver c))
    (e : P.Crossing ≃ Q.Crossing) (hloops : P.loops = Q.loops)
    (hedge : ∀ x i, Q.edge (e x, i + r x) =
      (e (P.flipEdge a b c (x, i)).1,
        (P.flipEdge a b c (x, i)).2 + r (P.flipEdge a b c (x, i)).1))
    (hV : ∀ x, W (e x) = V x)
    (hover : ∀ x i, V x = false → Q.isOver (e x, i + r x) = P.isOver (x, i))
    (hdir : ∀ x i, q.out (e x, i + r x) = o.out (x, i)) :
    ∃ (x y z : {c // V c = false}) (dT dM dB : Bool) (e' : _ ≃ _),
      ((gaussOfPD P o).classicalCode V).IsTriangle x y z dT dM dB ∧
        (gaussOfPD Q q).classicalCode W =
          (((gaussOfPD P o).classicalCode V).triangleFlip x y z).map e' := by
  obtain ⟨e', he'⟩ := classicalCode_eq_map_of_flip hab hbc hac h₁ h₂ h₃ e hloops hedge hV hover hdir
  obtain ⟨x, y, z, dT, dM, dB, hT, hs⟩ : ∃ (x y z : {c // V c = false}) (dT dM dB : Bool),
      ((gaussOfPD P o).classicalCode V).IsTriangle x y z dT dM dB ∧
        sideSwap P a b c = GaussCode.triangleSwap x.1 y.1 z.1 := by
    cases la : P.isOver a <;> cases lb : P.isOver b <;> cases lc : P.isOver c
    · simp [la, lb, lc] at hlayers
    · rw [← sideSwap_rotate hab hbc hac, ← sideSwap_rotate hbc hac.symm hab.symm]
      exact exists_isTriangle_classicalCode hac.symm hab hbc.symm h₃ h₁ h₂ hc ha hb lc lb
    · rw [← sideSwap_rotate hab hbc hac]
      exact exists_isTriangle_classicalCode hbc hac.symm hab.symm h₂ h₃ h₁ hb hc ha lb la
    · rw [← sideSwap_rotate hab hbc hac]
      exact exists_isTriangle_classicalCode hbc hac.symm hab.symm h₂ h₃ h₁ hb hc ha lb la
    · exact exists_isTriangle_classicalCode hab hbc hac h₁ h₂ h₃ ha hb hc la lc
    · rw [← sideSwap_rotate hab hbc hac, ← sideSwap_rotate hbc hac.symm hab.symm]
      exact exists_isTriangle_classicalCode hac.symm hab hbc.symm h₃ h₁ h₂ hc ha hb lc lb
    · exact exists_isTriangle_classicalCode hab hbc hac h₁ h₂ h₃ ha hb hc la lc
    · simp [la, lb, lc] at hlayers
  refine ⟨x, y, z, dT, dM, dB, e', hT, he'.trans ?_⟩
  rw [hs, GaussCode.classicalCode_triangleFlip]
  congr 1
  refine GaussCode.ext ?_ rfl rfl
  show _ * _ * _ = _ * _ * _
  rw [GaussCode.triangleSwap_inv hT.1 hT.2.1 hT.2.2.1]

/-! ### Curls and bigons -/

/-- The classical crossing of a curl is a kink. -/
theorem isKink_classicalCode {d : P.Dart} (h : P.edge d = P.rot d) (hd : V d.1 = false) :
    ((gaussOfPD P o).classicalCode V).IsKink ⟨d.1, hd⟩ :=
  (adjacent_of_curl P o h).symm.imp GaussCode.classicalCode_nxt_of_nxt
    GaussCode.classicalCode_nxt_of_nxt

/-- The two crossings of a bigon between an over and an under strand bound a bigon of the Gauss
code, one way round. -/
theorem exists_isBigon_classicalCode {a b : P.Dart} (hab : a.1 ≠ b.1)
    (h₁ : P.edge (P.rot a) = b) (h₂ : P.edge (P.rot b) = a) (hlev : P.isOver a ≠ P.isOver b)
    (ha : V a.1 = false) (hb : V b.1 = false) :
    ((gaussOfPD P o).classicalCode V).IsBigon ⟨a.1, ha⟩ ⟨b.1, hb⟩ ∨
      ((gaussOfPD P o).classicalCode V).IsBigon ⟨b.1, hb⟩ ⟨a.1, ha⟩ := by
  wlog la : P.isOver a = true generalizing a b
  · exact (this hab.symm h₂ h₁ hlev.symm hb ha
      (by revert la hlev; cases P.isOver a <;> cases P.isOver b <;> simp)).symm
  have lb : P.isOver b = false := by
    revert hlev
    rw [la]
    cases P.isOver b <;> simp
  have oa : o.out a = !o.out (P.rot b) := by rw [← h₂, o.out_edge]
  have ob : o.out b = !o.out (P.rot a) := by rw [← h₁, o.out_edge]
  have ra : P.isOver (a.1, a.2 + 1) = false := by
    rw [P.isOver_rot, show P.isOver (a.1, a.2) = _ from la]
    rfl
  have rb : P.isOver (b.1, b.2 + 1) = true := by
    rw [P.isOver_rot, show P.isOver (b.1, b.2) = _ from lb]
    rfl
  have hsgn : (gaussOfPD P o).sgn a.1 ≠ (gaussOfPD P o).sgn b.1 := by
    rw [gaussOfPD_sgn_eq P o a.1 a.2, gaussOfPD_sgn_eq P o b.1 b.2, ra, rb]
    show ((o.out a == o.out (P.rot a)) != false) ≠ ((o.out b == o.out (P.rot b)) != true)
    rw [oa, ob]
    cases o.out (P.rot a) <;> cases o.out (P.rot b) <;> simp
  obtain ⟨hup, hlow⟩ := adjacent_of_bigon P o h₁ h₂ la lb
  have hne : (⟨a.1, ha⟩ : {c // V c = false}) ≠ ⟨b.1, hb⟩ := fun h => hab (congrArg Subtype.val h)
  have hlow' := hlow.imp (GaussCode.classicalCode_nxt_of_nxt (G := gaussOfPD P o) (V := V)
      (x := ⟨a.1, ha⟩) (y := ⟨b.1, hb⟩))
    (GaussCode.classicalCode_nxt_of_nxt (G := gaussOfPD P o) (V := V)
      (x := ⟨b.1, hb⟩) (y := ⟨a.1, ha⟩))
  rcases hup with hup | hup
  · exact Or.inr ⟨hne.symm, hsgn.symm, GaussCode.classicalCode_nxt_of_nxt hup, hlow'.symm⟩
  · exact Or.inl ⟨hne, hsgn, GaussCode.classicalCode_nxt_of_nxt hup, hlow'⟩

end Picture

end Reidemeister
