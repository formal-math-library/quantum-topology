/-
Mirrors at the labels of a sublist: their classes and centralisers.
-/
import Canon.Lemmas.LowDimensionalTopology.ListedGroup.MirrorIso
import Canon.Lemmas.LowDimensionalTopology.Mirror.Centraliser

/-!
# The classes and centralisers of listed mirrors

In the presented group with a mirror at each label of a sublist, forgetting the mirrors is a
retraction onto the presented group of the list.  Conjugate mirrors sit at labels joined by a walk
of the sublist, and what commutes with a mirror is the value of a closed walk at its label, up to
the mirror itself.

## Main definitions and results

* `LowDimensionalTopology.ListedGroup.foldHom`: forgetting the mirrors.
* `LowDimensionalTopology.ListedGroup.exists_walk_of_isConj_mirrorVal`: conjugate mirrors.
* `LowDimensionalTopology.ListedGroup.exists_walk_of_commute_mirrorVal`: centralisers.
-/

open NormalSurfaces.Conjugacy (GenWord walkVal wordVal)

noncomputable section

namespace LowDimensionalTopology.ListedGroup

variable {c : ℕ × List (List ℕ)} {P L : List (List ℕ)} {a v w : ℕ}

/-- Forgetting the mirrors. -/
def foldHom (h : treeTest c a P = true) (L : List (List ℕ)) :
    listedGroup (mirrorPresentation c P L) →* listedGroup (listPresentation c P) :=
  (exists_mirrorHom h (MonoidHom.id _) (fun _ => 1) (fun _ _ => one_mul 1) (fun _ _ _ => rfl)
    fun _ _ _ => by simp).choose

/-- It is a retraction. -/
theorem foldHom_mirrorIncl (h : treeTest c a P = true) (g : listedGroup (listPresentation c P)) :
    foldHom h L (mirrorIncl h L g) = g :=
  DFunLike.congr_fun (exists_mirrorHom h (MonoidHom.id _) (fun _ => 1) (fun _ _ => one_mul 1)
    (fun _ _ _ => rfl) fun _ _ _ => by simp).choose_spec.1 g

/-- It forgets the mirrors. -/
theorem foldHom_mirrorVal (h : treeTest c a P = true) (hv : v ≤ c.1) :
    foldHom h L (mirrorVal c P L v) = 1 :=
  (exists_mirrorHom h (MonoidHom.id _) (fun _ => 1) (fun _ _ => one_mul 1)
    (fun _ _ _ => rfl) fun _ _ _ => by simp).choose_spec.2 v hv

/-- The word of a walk in the group with mirrors is the included element of the walk. -/
theorem listedVal_walkWord_mirror (h : treeTest c a P = true) {x y : ℕ} {l : List ℕ}
    (hl : isWalk c x y l) :
    listedVal (mirrorPresentation c P L) (walkWord l) = mirrorIncl h L (walkElt c P l) := by
  rw [walkElt, ← wordVal_walkWord, toListed_wordVal]
  have hw : ∀ w : GenWord, (∀ p ∈ w, p.1 < pairBound c) →
      listedVal (mirrorPresentation c P L) w =
        mirrorIncl h L (listedVal (listPresentation c P) w) := by
    intro w hw
    induction w with
    | nil => exact (map_one (mirrorIncl h L)).symm
    | cons p t ih =>
      rw [show p :: t = [p] ++ t from rfl, listedVal_append, listedVal_append, map_mul,
        ← ih fun q hq => hw q (List.mem_cons_of_mem _ hq)]
      congr 1
      obtain ⟨k, _ | _⟩ := p
      · rw [show [(k, false)] = FreeGroup.invRev [(k, true)] from rfl, listedVal_invRev,
          listedVal_invRev, map_inv, mirrorIncl_pair h (hw _ List.mem_cons_self)]
      · exact (mirrorIncl_pair h (hw _ List.mem_cons_self)).symm
  exact hw _ fun p hp => lt_pairBound_of_mem_walkWord (le_of_isWalk hl) hp

/-- The element of a composite of walks. -/
theorem walkElt_append {x y z : ℕ} {l l' : List ℕ} (hl : isWalk c x y l) (hl' : isWalk c y z l') :
    walkElt c P (l ++ l'.tail) = walkElt c P l * walkElt c P l' := by
  rw [walkElt, (isWalk_append hl hl').2, map_mul]
  rfl

/-- The element of a reversed walk. -/
theorem walkElt_reverse {x y : ℕ} {l : List ℕ} (hl : isWalk c x y l) :
    walkElt c P l.reverse = (walkElt c P l)⁻¹ := by
  rw [walkElt, (isWalk_reverse hl).2, map_inv]
  rfl

/-- The mirrors at the ends of a walk of the sublist are conjugate by its element. -/
theorem mirrorVal_eq_conj_of_walk (h : treeTest c a P = true) {l : List ℕ}
    (hl : isWalk (c.1, L) v w l) :
    mirrorVal c P L w =
      (mirrorIncl h L (walkElt c P l))⁻¹ * mirrorVal c P L v * mirrorIncl h L (walkElt c P l) := by
  rw [mul_assoc]
  exact eq_inv_mul_of_mul_eq (mirrorVal_walk h hl).symm

/-- **Conjugate mirrors lie in one class.** -/
theorem exists_walk_of_isConj_mirrorVal (h : treeTest c a P = true)
    (hv : SameMember (c.1, L) v v) (hw : SameMember (c.1, L) w w)
    (hconj : IsConj (mirrorVal c P L v) (mirrorVal c P L w)) :
    ∃ l, isWalk (c.1, L) v w l := by
  classical
  let s : ℕ → Multiplicative (ZMod 2) := fun x =>
    if SameMember (c.1, L) x x ∧ ∃ l, isWalk (c.1, L) v x l then Multiplicative.ofAdd 1 else 1
  have hstep : ∀ x y, SameMember (c.1, L) x y → s x = s y := fun x y hxy => by
    simp only [s]
    refine if_congr ⟨fun ⟨_, l, hl⟩ => ⟨hxy.right, _, (isWalk_concat hl hxy).1⟩,
      fun ⟨_, l, hl⟩ => ⟨hxy.left, _, (isWalk_concat hl hxy.symm).1⟩⟩ rfl rfl
  obtain ⟨F, -, hF⟩ := exists_mirrorHom (L := L) h 1 s
    (fun x _ => by simp only [s]; split_ifs <;> decide) (fun x _ hx => if_neg fun hs => hx hs.1)
    fun x y hxy => by simp [hstep x y hxy]
  have he : F (mirrorVal c P L v) = F (mirrorVal c P L w) :=
    isConj_iff_eq.1 (F.map_isConj hconj)
  rw [hF v hv.1, hF w hw.1, show s v = Multiplicative.ofAdd 1 from
    if_pos ⟨hv, [v], isWalk_singleton.2 ⟨rfl, rfl, hv⟩⟩] at he
  by_contra hno
  rw [show s w = 1 from if_neg fun hs => hno hs.2] at he
  exact absurd he (by decide)

/-- **What commutes with a mirror is a closed walk, up to the mirror.** -/
theorem exists_walk_of_commute_mirrorVal (h : treeTest c a P = true)
    (hL : ∀ m ∈ L, ∃ M ∈ c.2, m ⊆ M) (hw : SameMember (c.1, L) w w)
    {u : listedGroup (mirrorPresentation c P L)} (hu : Commute u (mirrorVal c P L w)) :
    ∃ l, isWalk (c.1, L) w w l ∧ (u = mirrorIncl h L (walkElt c P l) ∨
      u = mirrorIncl h L (walkElt c P l) * mirrorVal c P L w) := by
  classical
  let r : Setoid {x // SameMember (c.1, L) x x} :=
    { r := fun x y => ∃ l, isWalk (c.1, L) x.1 y.1 l
      iseqv := ⟨fun x => ⟨[x.1], isWalk_singleton.2 ⟨rfl, rfl, x.2⟩⟩,
        fun ⟨_, h⟩ => ⟨_, (isWalk_reverse h).1⟩,
        fun ⟨_, h⟩ ⟨_, h'⟩ => ⟨_, (isWalk_append h h').1⟩⟩ }
  let rep : Quotient r → ℕ := fun q => q.out.1
  have hrep : ∀ x, SameMember (c.1, L) x x → ∃! q, ∃ l, isWalk (c.1, L) (rep q) x l := by
    intro x hx
    refine ⟨⟦⟨x, hx⟩⟧, Quotient.mk_out (s := r) ⟨x, hx⟩, fun q hq => ?_⟩
    exact (Quotient.out_eq q).symm.trans (Quotient.sound (s := r) (b := ⟨x, hx⟩) hq)
  obtain ⟨e, he, hej, -⟩ := exists_mirrorEquiv h hL rep (fun q => q.out.2) hrep
  obtain ⟨q, ⟨m, hm⟩, -⟩ := hrep w hw
  set M := mirrorIncl h L (walkElt c P m) with hM
  have hrw := mirrorVal_eq_conj_of_walk (P := P) h hm
  have hc : Commute (M * u * M⁻¹) (mirrorVal c P L (rep q)) := by
    rw [commute_iff_eq]
    have := hu.eq
    rw [hrw, ← hM] at this
    calc M * u * M⁻¹ * mirrorVal c P L (rep q)
        = M * (u * (M⁻¹ * mirrorVal c P L (rep q) * M)) * M⁻¹ := by group
      _ = _ := by rw [this]; group
  have hc' := hc.map e.toMonoidHom
  rw [MulEquiv.coe_toMonoidHom, hej] at hc'
  obtain ⟨g, hg, hgu⟩ := MirrorGroup.eq_incl_or_eq_incl_mul_mirror hc'
  obtain ⟨l, hl, rfl⟩ := (mem_walkSubgroup hL (q.out.2)).1 hg
  obtain ⟨hmr, -⟩ := isWalk_reverse hm
  obtain ⟨h₁, -⟩ := isWalk_append hmr hl
  refine ⟨_, (isWalk_append h₁ hm).1, ?_⟩
  have hval : walkElt c P (m.reverse ++ l.tail ++ m.tail) =
      (walkElt c P m)⁻¹ * walkElt c P l * walkElt c P m := by
    rw [walkElt_append (isWalk_of_sublist hL h₁) (isWalk_of_sublist hL hm),
      walkElt_append (isWalk_of_sublist hL hmr) (isWalk_of_sublist hL hl),
      walkElt_reverse (isWalk_of_sublist hL hm)]
  rw [hval, map_mul, map_mul, map_inv, ← hM]
  rcases hgu with hgu | hgu
  · rw [← he] at hgu
    rw [← e.injective hgu]
    left
    group
  · rw [← he, ← hej q, ← map_mul] at hgu
    refine Or.inr ?_
    rw [hrw, ← hM]
    calc u = M⁻¹ * (M * u * M⁻¹) * M := by group
      _ = _ := by rw [e.injective hgu]; group

end LowDimensionalTopology.ListedGroup

end
