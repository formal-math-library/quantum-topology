/-
Certified lists of members of two exact lattice vertices.
-/
import Canon.Lemmas.LowDimensionalTopology.GraphCode.PieceCode
import Canon.Lemmas.LowDimensionalTopology.GraphCode.WitnessTests
import Canon.Lemmas.LowDimensionalTopology.HyperbolicPieces.LatticeMembers

/-!
# Members of two lattice vertices from a certificate

The isomorphisms of a complete list are word maps.  For each of them a certificate gives at every
end the image and the matrix with a conjugator and derivations, and at every mirror the image
with a conjugator and a derivation.  These data are a list of members, and they exist when every
isomorphism that keeps the parity sends mirrors to conjugates of mirrors.

## Main definitions

* `LowDimensionalTopology.Exact.IsCodedVertex`, `LowDimensionalTopology.Exact.MemberCheck`,
  `LowDimensionalTopology.Exact.membersTest`, `LowDimensionalTopology.Exact.memberList`.

## Main results

* `LowDimensionalTopology.Exact.exists_isMemberList`: soundness.
* `LowDimensionalTopology.Exact.exists_membersTest`: completeness.
* `LowDimensionalTopology.Exact.primrec_membersTest`, `LowDimensionalTopology.Exact.primrec_memberList`.
-/

open Hyperbolic Hyperbolic.HalfSpaceModel NormalSurfaces.Conjugacy
open LowDimensionalTopology.GraphSystems LowDimensionalTopology.AffineGluing

noncomputable section

namespace LowDimensionalTopology.Exact

/-- The ends and the mirrors of the vertex are numbered from `o` and `mo` and given by words. -/
structure IsCodedVertex (P : Presentation) (X : MarkedVertex (listedGroup P))
    (ws : List EndWords) (us : List GenWord) (o mo : ℕ) : Prop where
  /-- The numbers of the ends. -/
  ends : X.ends = (List.range ws.length).map fun i => o + i
  /-- The words of the ends. -/
  mark : ∀ i < ws.length, MarkedCode.IsMarkOf P (ws.getD i (false, [], [], [])) (X.mark (o + i))
  /-- The numbers of the mirrors. -/
  mirrors : X.mirrors = (List.range us.length).map fun i => mo + i
  /-- The words of the mirrors. -/
  mirror : ∀ i < us.length, X.mirror (mo + i) = listedVal P (us.getD i [])

/-- The image of each end with its matrix, and of each mirror, with conjugators and derivations. -/
abbrev MemberCheck : Type :=
  List ((ℕ × Constants) × GenWord × List Derivation) × List (ℕ × GenWord × Derivation)

/-- The check of an end in a member check. -/
def endImage (k : MemberCheck) (i : ℕ) : (ℕ × Constants) × GenWord × List Derivation :=
  k.1.getD i ((0, (0, 0), (0, 0)), [], [])

/-- The check of a mirror in a member check. -/
def mirrorImage (k : MemberCheck) (i : ℕ) : ℕ × GenWord × Derivation :=
  k.2.getD i (0, [], [])

/-- The word map acts by the data. -/
def memberCheck (Q : Presentation) (ws ws' : List EndWords) (us us' t : List GenWord)
    (k : MemberCheck) : Bool :=
  decide (k.1.length = ws.length) && decide (k.2.length = us.length) &&
    ((List.range ws.length).all fun i =>
      decide ((endImage k i).1.1 < ws'.length) &&
        LowDimensionalTopology.endTest Q t (endImage k i).1.2 (ws.getD i (false, [], [], []))
          (ws'.getD (endImage k i).1.1 (false, [], [], [])) (endImage k i).2) &&
    (List.range us.length).all fun i =>
      decide ((mirrorImage k i).1 < us'.length) &&
        conjTest Q (substitute t (us.getD i [])) (us'.getD (mirrorImage k i).1 [])
          (mirrorImage k i).2

/-- **The test of the members** of a list of isomorphisms. -/
def membersTest (Q : Presentation) (ws ws' : List EndWords) (us us' : List GenWord)
    (ts : List (List GenWord)) (ks : List MemberCheck) : Bool :=
  decide (ks.length = ts.length) && (List.range ts.length).all fun i =>
    memberCheck Q ws ws' us us' (ts.getD i []) (ks.getD i ([], []))

/-- The ends of a check with their images and matrices. -/
def checkEnds (o o' : ℕ) (k : MemberCheck) : EndData :=
  (List.range k.1.length).map fun i => ((o + i, o' + (endImage k i).1.1), (endImage k i).1.2)

/-- The mirrors of a check with their images. -/
def checkMirrors (mo mo' : ℕ) (k : MemberCheck) : List (ℕ × ℕ) :=
  (List.range k.2.length).map fun i => (mo + i, mo' + (mirrorImage k i).1)

/-- **The members of the checks.** -/
def memberList (o o' mo mo' : ℕ) (ks : List MemberCheck) : List Member :=
  ks.map fun k => (constFamily (checkEnds o o' k), checkMirrors mo mo' k)

variable {P Q : Presentation} {X : MarkedVertex (listedGroup P)}
  {X' : MarkedVertex (listedGroup Q)} {ws ws' : List EndWords} {us us' : List GenWord}
  {o o' mo mo' : ℕ} {J J' : Type*} {D : LatticeData (listedGroup P) J}
  {D' : LatticeData (listedGroup Q) J'} {ρ : listedGroup P →* (HalfSpaceModel 2 ≃ᵢ HalfSpaceModel
  2)}
  {ρ' : listedGroup Q →* (HalfSpaceModel 2 ≃ᵢ HalfSpaceModel 2)} {ts : List (List GenWord)}
  {e : Fin ts.length → listedGroup P ≃* listedGroup Q}

/-- **Passing checks of a complete list are the members.** -/
theorem exists_isMemberList (hX : IsCodedVertex P X ws us o mo)
    (hX' : IsCodedVertex Q X' ws' us' o' mo') (h' : D'.IsCertificate ρ' X'.parity.ker)
    (hm' : D'.Marks X'.ends X'.mark)
    (he : ∀ k w, e k (listedVal P w) = listedVal Q (substitute ts[k] w))
    (hK : ∀ k, X.parity.ker.map (e k).toMonoidHom = X'.parity.ker)
    (hcomplete : ∀ φ : listedGroup P ≃* listedGroup Q,
      X.parity.ker.map φ.toMonoidHom = X'.parity.ker → ∃ k x, ∀ g, φ g = x * e k g * x⁻¹)
    {ks : List MemberCheck} (ht : membersTest Q ws ws' us us' ts ks = true) :
    IsMemberList X X' (memberList o o' mo mo' ks) (LatticeData.latticeLies e) := by
  simp only [membersTest, memberCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at ht
  obtain ⟨hlen, hall⟩ := ht
  have hks : memberList o o' mo mo' ks = LatticeData.latticeMembers
      (fun i : Fin ts.length => checkEnds o o' (ks.getD i ([], [])))
      fun i => checkMirrors mo mo' (ks.getD i ([], [])) := by
    refine List.ext_getElem (by simp [memberList, LatticeData.latticeMembers, hlen])
      fun i hi _ => ?_
    have hi' : i < ks.length := by simpa [memberList] using hi
    simp [memberList, LatticeData.latticeMembers, hi']
  rw [hks]
  refine h'.isMemberList hm' (fun i => LatticeData.keepsParity_iff.2 (hK i)) (fun i => ?_)
    (fun i d => ?_) (fun i a ha => ?_) (fun i j hj => ?_) (fun i j j₁ j₂ h₁ h₂ => ?_) hcomplete
  · rw [checkEnds, List.map_map]
    exact List.nodup_range.map fun a b (hab : o + a = o + b) => Nat.add_left_cancel hab
  · obtain ⟨⟨⟨hl, -⟩, -⟩, -⟩ := hall i i.2
    rw [hX.ends]
    simp only [checkEnds, hl, List.mem_map, List.mem_range]
    exact ⟨fun ⟨_, ⟨a, ha, rfl⟩, hd⟩ => ⟨a, ha, hd⟩, fun ⟨a, ha, hd⟩ => ⟨_, ⟨a, ha, rfl⟩, hd⟩⟩
  · obtain ⟨⟨⟨hl, -⟩, hends⟩, -⟩ := hall i i.2
    obtain ⟨l, hl', rfl⟩ := List.mem_map.1 ha
    rw [List.mem_range, hl] at hl'
    obtain ⟨hlt, htest⟩ := hends l hl'
    refine ⟨by rw [hX'.ends]; exact List.mem_map.2 ⟨_, List.mem_range.2 hlt, rfl⟩,
        (actsExactly_of_endTest ?_ (hX.mark l hl')
      (hX'.mark _ hlt) htest).actsAt.actsBy⟩
    intro u
    rw [List.getD_eq_getElem _ _ i.2]
    exact he i u
  · obtain ⟨⟨⟨-, hl⟩, -⟩, hmir⟩ := hall i i.2
    rw [hX.mirrors] at hj
    obtain ⟨l, hl', rfl⟩ := List.mem_map.1 hj
    rw [List.mem_range] at hl'
    obtain ⟨hlt, htest⟩ := hmir l hl'
    refine ⟨mo' + (mirrorImage (ks.getD i ([], [])) l).1,
      by rw [hX'.mirrors]; exact List.mem_map.2 ⟨_, List.mem_range.2 hlt, rfl⟩,
      List.mem_map.2 ⟨l, List.mem_range.2 (hl.symm ▸ hl'), rfl⟩, isConj_iff.2 ⟨listedVal Q
        (mirrorImage (ks.getD i ([], [])) l).2.1, ?_⟩⟩
    have h1 := eq_one_of_isTrivialWord htest
    rw [List.getD_eq_getElem _ _ i.2, listedVal_append, listedVal_append, listedVal_append,
      listedVal_invRev, listedVal_invRev, mul_inv_eq_one] at h1
    rw [hX.mirror l hl', hX'.mirror _ hlt, he, ← h1]
    rfl
  · simp only [checkMirrors, List.mem_map, List.mem_range, Prod.mk.injEq] at h₁ h₂
    obtain ⟨a, -, rfl, rfl⟩ := h₁
    obtain ⟨b, -, hb, rfl⟩ := h₂
    rw [Nat.add_left_cancel hb]

/-- **The checks exist** for isomorphisms that send mirrors to conjugates of mirrors. -/
theorem exists_membersTest [Finite J] [Finite J'] [X.parity.ker.FiniteIndex]
    [X'.parity.ker.FiniteIndex] (hX : IsCodedVertex P X ws us o mo)
    (hX' : IsCodedVertex Q X' ws' us' o' mo') (h : D.IsCertificate ρ X.parity.ker)
    (h' : D'.IsCertificate ρ' X'.parity.ker)
    (htf : ∀ g ∈ X.parity.ker, IsOfFinOrder g → g = 1)
    (htf' : ∀ g ∈ X'.parity.ker, IsOfFinOrder g → g = 1) (hm : D.Marks X.ends X.mark)
    (hm' : D'.Marks X'.ends X'.mark)
    (he : ∀ k w, e k (listedVal P w) = listedVal Q (substitute ts[k] w))
    (hK : ∀ k, X.parity.ker.map (e k).toMonoidHom = X'.parity.ker)
    (hmir : ∀ ψ, KeepsParity X X' ψ → ∀ j ∈ X.mirrors,
      ∃ j' ∈ X'.mirrors, IsConj (ψ (X.mirror j)) (X'.mirror j')) :
    ∃ ks, membersTest Q ws ws' us us' ts ks = true := by
  have hone : ∀ k : Fin ts.length, ∃ c : MemberCheck,
      memberCheck Q ws ws' us us' (ts.getD k []) c = true := fun k => by
    rw [List.getD_eq_getElem _ _ k.2]
    have hend : ∀ i < ws.length, ∃ q : (ℕ × Constants) × GenWord × List Derivation,
        (decide (q.1.1 < ws'.length) && LowDimensionalTopology.endTest Q ts[k] q.1.2
          (ws.getD i (false, [], [], [])) (ws'.getD q.1.1 (false, [], [], [])) q.2) = true := by
      intro i hi
      obtain ⟨d, hd, M, hM⟩ := h.exists_actsBy htf htf' h' hm hm' (e k) (hK k) (e := o + i)
        (by simp [hX.ends, hi])
      rw [hX'.ends] at hd
      obtain ⟨i', hi', rfl⟩ := List.mem_map.1 hd
      rw [List.mem_range] at hi'
      obtain ⟨x, hx⟩ := hM.exists_actsExactly
      obtain ⟨c, rfl⟩ := exists_listedVal_eq x
      obtain ⟨ds, hds⟩ := exists_endTest (fun u => he k u) (hX.mark i hi) (hX'.mark i' hi') hx
      exact ⟨((i', (M 0 0, M 0 1), (M 1 0, M 1 1)), c, ds),
        by simp only [hi', hds, decide_true, Bool.true_and]⟩
    have hmirror : ∀ i < us.length, ∃ q : ℕ × GenWord × Derivation,
        (decide (q.1 < us'.length) &&
          conjTest Q (substitute ts[k] (us.getD i [])) (us'.getD q.1 []) q.2) = true := by
      intro i hi
      obtain ⟨j', hj', hconj⟩ := hmir (e k) (LatticeData.keepsParity_iff.2 (hK k)) (mo + i)
        (by simp [hX.mirrors, hi])
      rw [hX'.mirrors] at hj'
      obtain ⟨i', hi', rfl⟩ := List.mem_map.1 hj'
      rw [List.mem_range] at hi'
      obtain ⟨x, hx⟩ := isConj_iff.1 hconj
      obtain ⟨c, rfl⟩ := exists_listedVal_eq x
      rw [hX.mirror i hi, hX'.mirror i' hi', he] at hx
      obtain ⟨d, hd⟩ := exists_isTrivialWord (P := Q)
        (w := c ++ substitute ts[k] (us.getD i []) ++ FreeGroup.invRev c ++
          FreeGroup.invRev (us'.getD i' []))
        (by simp only [listedVal_append, listedVal_invRev, mul_inv_eq_one]; exact hx)
      exact ⟨(i', c, d), by simp only [hi', decide_true, Bool.true_and, conjTest]; exact hd⟩
    choose a ha using fun i : Fin ws.length => hend i i.2
    choose b hb using fun i : Fin us.length => hmirror i i.2
    refine ⟨(List.ofFn a, List.ofFn b), ?_⟩
    simp only [memberCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
      List.length_ofFn, true_and]
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · simpa [endImage, hi] using ha ⟨i, hi⟩
    · simpa [mirrorImage, hi] using hb ⟨i, hi⟩
  choose c hc using hone
  refine ⟨List.ofFn c, ?_⟩
  simp only [membersTest, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    List.length_ofFn, true_and]
  intro i hi
  simpa [hi] using hc ⟨i, hi⟩

section Computability

open Primrec

-- The types of the intermediate tuples are long products.
set_option synthInstance.maxSize 4096

/-- **The test of the members is primitive recursive.** -/
theorem primrec_membersTest :
    Primrec fun q : ((Presentation × (List EndWords × List EndWords) ×
        (List GenWord × List GenWord)) × List (List GenWord)) × List MemberCheck =>
      membersTest q.1.1.1 q.1.1.2.1.1 q.1.1.2.1.2 q.1.1.2.2.1 q.1.1.2.2.2 q.1.2 q.2 := by
  let α := (((Presentation × (List EndWords × List EndWords) ×
    (List GenWord × List GenWord)) × List (List GenWord)) × List MemberCheck) × ℕ
  have hQ : Primrec fun z : α => z.1.1.1.1 := fst.comp (fst.comp (fst.comp fst))
  have hws : Primrec fun z : α => z.1.1.1.2.1.1 :=
    fst.comp (fst.comp (snd.comp (fst.comp (fst.comp fst))))
  have hws' : Primrec fun z : α => z.1.1.1.2.1.2 :=
    snd.comp (fst.comp (snd.comp (fst.comp (fst.comp fst))))
  have hus : Primrec fun z : α => z.1.1.1.2.2.1 :=
    fst.comp (snd.comp (snd.comp (fst.comp (fst.comp fst))))
  have hus' : Primrec fun z : α => z.1.1.1.2.2.2 :=
    snd.comp (snd.comp (snd.comp (fst.comp (fst.comp fst))))
  have ht : Primrec fun z : α => z.1.1.2.getD z.2 [] :=
    (list_getD []).comp (snd.comp (fst.comp fst)) snd
  have hk : Primrec fun z : α => z.1.2.getD z.2 ([], []) :=
    (list_getD ([], [])).comp (snd.comp fst) snd
  have he : Primrec fun z : α × ℕ => endImage (z.1.1.2.getD z.1.2 ([], [])) z.2 :=
    (list_getD _).comp (fst.comp (hk.comp fst)) snd
  have hm : Primrec fun z : α × ℕ => mirrorImage (z.1.1.2.getD z.1.2 ([], [])) z.2 :=
    (list_getD _).comp (snd.comp (hk.comp fst)) snd
  have hend := Primrec.and.comp
    (Primrec.nat_lt.comp (fst.comp (fst.comp he)) (list_length.comp (hws'.comp fst))).decide
    (LowDimensionalTopology.primrec_endTest.comp (Primrec.pair (Primrec.pair
      (Primrec.pair (hQ.comp fst) (ht.comp fst)) (Primrec.pair (snd.comp (fst.comp he))
        (Primrec.pair ((list_getD ((false, [], [], []) : EndWords)).comp (hws.comp fst) snd)
          ((list_getD ((false, [], [], []) : EndWords)).comp (hws'.comp fst)
              (fst.comp (fst.comp he)))))) (snd.comp he)))
  have hmir := Primrec.and.comp
    (Primrec.nat_lt.comp (fst.comp hm) (list_length.comp (hus'.comp fst))).decide
    (primrec_conjTest.comp (Primrec.pair (Primrec.pair (hQ.comp fst) (Primrec.pair
      (primrec_substitute.comp (ht.comp fst) ((list_getD []).comp (hus.comp fst) snd))
      ((list_getD []).comp (hus'.comp fst) (fst.comp hm)))) (snd.comp hm)))
  exact (Primrec.and.comp
    (Primrec.eq.comp (list_length.comp snd) (list_length.comp (snd.comp fst))).decide
    (primrec_all_range (list_length.comp (snd.comp fst))
      (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp
        (Primrec.eq.comp (list_length.comp (fst.comp hk)) (list_length.comp hws)).decide
        (Primrec.eq.comp (list_length.comp (snd.comp hk)) (list_length.comp hus)).decide)
        (primrec_all_range (list_length.comp hws) hend.to₂))
        (primrec_all_range (list_length.comp hus) hmir.to₂)).to₂)).of_eq fun _ => rfl

/-- **The members are primitive recursive.** -/
theorem primrec_memberList :
    Primrec fun q : ((ℕ × ℕ) × ℕ × ℕ) × List MemberCheck =>
      memberList q.1.1.1 q.1.1.2 q.1.2.1 q.1.2.2 q.2 := by
  let α := (((ℕ × ℕ) × ℕ × ℕ) × List MemberCheck) × MemberCheck
  have hends : Primrec fun z : α => checkEnds z.1.1.1.1 z.1.1.1.2 z.2 :=
    list_map (list_range.comp (list_length.comp (fst.comp snd)))
      (Primrec.pair
        (Primrec.pair (nat_add.comp (fst.comp (fst.comp (fst.comp (fst.comp fst)))) snd)
          (nat_add.comp (snd.comp (fst.comp (fst.comp (fst.comp fst))))
            (fst.comp (fst.comp ((list_getD _).comp (fst.comp (snd.comp fst)) snd)))))
        (snd.comp (fst.comp ((list_getD _).comp (fst.comp (snd.comp fst)) snd)))).to₂
  have hmirs : Primrec fun z : α => checkMirrors z.1.1.2.1 z.1.1.2.2 z.2 :=
    list_map (list_range.comp (list_length.comp (snd.comp snd)))
      (Primrec.pair (nat_add.comp (fst.comp (snd.comp (fst.comp (fst.comp fst)))) snd)
        (nat_add.comp (snd.comp (snd.comp (fst.comp (fst.comp fst))))
          (fst.comp ((list_getD _).comp (snd.comp (snd.comp fst)) snd)))).to₂
  exact list_map snd (Primrec.pair (primrec_constFamily.comp hends) hmirs).to₂

end Computability

end LowDimensionalTopology.Exact
