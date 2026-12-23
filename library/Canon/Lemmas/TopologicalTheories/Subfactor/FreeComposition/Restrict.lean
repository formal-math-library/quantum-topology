/-
Restriction of a presented planar algebra to a family of subalgebras closed under all tangles.
-/
import Canon.Lemmas.PlanarAlgebra.AnnularMap
import Canon.Lemmas.PlanarAlgebra.GeneratedSubspace
import Canon.Lemmas.PlanarAlgebra.PresentationOfHom
import Canon.Lemmas.PlanarAlgebra.PresentationCongr
import Canon.Lemmas.PlanarAlgebra.RelabelOperations
import Canon.Lemmas.PlanarAlgebra.TraceBasics
import Canon.PlanarAlgebra.RightTrace
import Canon.PlanarAlgebra.SubfactorPlanarAlgebra

/-!
# Planar subalgebras as presented planar algebras

Let a planar algebra be presented on its own elements, every box having its label as value, and
let `S k` be star-subalgebras of the levels which the tangles labelled by them do not leave. Then
the `S k` are presented on themselves by the restricted maps, and they form a subfactor planar
algebra when the given one is one.

## Main results

* `FarTopology.Subfactor.FreeComposition.exists_restrict`: the restricted presentation.
* `FarTopology.Subfactor.FreeComposition.IsRestriction.isSubfactorPlanarAlgebra`: it is a subfactor
  planar
  algebra.
-/

namespace FarTopology.Subfactor.FreeComposition

open PlanarAlgebraB

universe v

variable {P : ℕ → Type v} [∀ k, Ring (P k)] [∀ k, StarRing (P k)] [∀ k, Algebra ℂ (P k)]
  [∀ k, StarModule ℂ (P k)] {incl : ∀ k, P k →ₐ[ℂ] P (k + 1)}

/-- The value in `Φ` of a tangle labelled by members of the subalgebras. -/
noncomputable def tangleValue (Φ : Presentation ℂ P P incl) (S : ∀ k, StarSubalgebra ℂ (P k))
    (k : ℕ) (T : TangleB (fun j => S j) false k k) : P k :=
  Φ.toFun k (MonoidAlgebra.of ℂ _ (TangleB.relabel (fun _ => Subtype.val) T))

/-- A presentation of the subalgebras `S` on themselves restricts `Φ`: each tangle has the value
that it has in `Φ`. -/
def IsRestriction (Φ : Presentation ℂ P P incl) (S : ∀ k, StarSubalgebra ℂ (P k))
    {ι : ∀ k, S k →ₐ[ℂ] S (k + 1)}
    (Ψ : Presentation ℂ (fun k => S k) (fun k => S k) ι) : Prop :=
  ∀ (k : ℕ) (T : TangleB (fun j => S j) false k k),
    (Ψ.toFun k (MonoidAlgebra.of ℂ _ T) : P k) = tangleValue Φ S k T

variable (Φ : Presentation ℂ P P incl)
  (hbox : ∀ k x, Φ.toFun k (MonoidAlgebra.of ℂ _ (TangleB.box x)) = x)
  (S : ∀ k, StarSubalgebra ℂ (P k))
  (hclosed : ∀ k T, tangleValue Φ S k T ∈ S k)

include hbox hclosed

/-- Adding a string keeps the subalgebras. -/
theorem incl_mem {k : ℕ} {x : P k} (hx : x ∈ S k) : incl k x ∈ S (k + 1) := by
  have h := hclosed (k + 1) (TangleB.box (⟨x, hx⟩ : S k)).addStrand
  rwa [tangleValue, TangleB.relabel_addStrand, TangleB.relabel_box, Φ.map_addStrand, hbox] at h

/-- **The restricted presentation.** -/
theorem exists_restrict :
    ∃ (ι : ∀ k, S k →ₐ[ℂ] S (k + 1)) (Ψ : Presentation ℂ (fun k => S k) (fun k => S k) ι),
      (∀ k (x : S k), (ι k x : P (k + 1)) = incl k x) ∧ IsRestriction Φ S Ψ := by
  let ι : ∀ k, S k →ₐ[ℂ] S (k + 1) := fun k =>
    ((incl k).comp (S k).toSubalgebra.val).codRestrict (S (k + 1)).toSubalgebra
      fun x => incl_mem Φ hbox S hclosed x.2
  let val : ∀ k, TangleB (fun j => S j) false k k →* S k := fun k =>
    { toFun := fun T => ⟨tangleValue Φ S k T, hclosed k T⟩
      map_one' := Subtype.ext (by
        show tangleValue Φ S k 1 = 1
        rw [tangleValue, TangleB.relabel_one, Φ.toFun_of_one])
      map_mul' := fun T T' => Subtype.ext (by
        show tangleValue Φ S k (T * T') = tangleValue Φ S k T * tangleValue Φ S k T'
        rw [tangleValue, TangleB.relabel_mul, Φ.toFun_of_mul]
        rfl) }
  have hval : ∀ k (x : S k), val k (TangleB.box x) = x := fun k x => Subtype.ext (by
    show tangleValue Φ S k _ = _
    rw [tangleValue, TangleB.relabel_box, hbox])
  have hann : ∀ (j k : ℕ) (A : AnnularTangle (fun i => S i) j k), ∃ F : S j →ₗ[ℂ] S k,
      ∀ T, val k (A.act T) = F (val j T) := by
    intro j k A
    obtain ⟨u, v, p, c, hu, hp, hs, hv, hA⟩ := A.exists_act_eq_context
    set U : List (Slice P) := u.map (Slice.relabel fun _ => Subtype.val)
    set V : List (Slice P) := v.map (Slice.relabel fun _ => Subtype.val)
    have hU : Valid false k U c := (valid_map_relabel _).2 hu
    have hV : Valid false c V k := (valid_map_relabel _).2 hv
    have hw : Valid (L := Holed P) false k
        (U.map Slice.unholed ++ (p, Sum.inr ⟨j, none⟩) :: V.map Slice.unholed) k ∧
        holes (U.map Slice.unholed ++ (p, Sum.inr ⟨j, none⟩) :: V.map Slice.unholed) = [j] := by
      refine ⟨hU.map_unholed.append ⟨⟨hp, hs⟩, ?_⟩, ?_⟩
      · show Valid false (c - j + j) _ k
        rw [show c - j + j = c by omega]
        exact hV.map_unholed
      · rw [holes_append, holes_cons, holes_map_unholed, holes_map_unholed]
        rfl
    set A' := AnnularTangle.ofWord _ hw
    have hfill : ∀ t : List (Slice P),
        fill t (U.map Slice.unholed ++ (p, Sum.inr ⟨j, none⟩) :: V.map Slice.unholed) =
          U ++ t.map (Slice.shift p) ++ V := fun t => by
      rw [fill_append, fill_cons, fill_map_unholed, fill_map_unholed, List.append_assoc]
      rfl
    -- the relabelled action is the action of the relabelled annular tangle
    have hact : ∀ T : TangleB (fun i => S i) false j j,
        TangleB.relabel (fun _ => Subtype.val) (A.act T) =
          A'.act (TangleB.relabel (fun _ => Subtype.val) T) := by
      intro T
      obtain ⟨t, ht, rfl⟩ := T.exists_ofWord
      obtain ⟨h', e⟩ := hA t ht
      rw [e, TangleB.relabel_ofWord, TangleB.relabel_ofWord, AnnularTangle.act_ofWord]
      refine TangleB.ofWord_congr ?_ _ _
      rw [hfill, List.map_append, List.map_append, TangleB.map_shift_relabel]
    have hG : ∃ G : P j →ₗ[ℂ] P k, ∀ x,
        Φ.toFun k (MonoidAlgebra.mapDomain A'.act x) = G (Φ.toFun j x) := by
      obtain ⟨s, hs'⟩ := (Φ.toFun j).toLinearMap.exists_rightInverse_of_surjective
        (LinearMap.range_eq_top.2 (Φ.surjective j))
      refine ⟨((Φ.toFun k).toLinearMap.comp (MonoidAlgebra.mapDomainLinearMap ℂ ℂ A'.act)).comp s,
        fun x => ?_⟩
      exact Φ.toFun_mapDomain_act_congr A' (LinearMap.congr_fun hs' _).symm
    obtain ⟨G, hG⟩ := hG
    have key : ∀ T, tangleValue Φ S k (A.act T) = G (tangleValue Φ S j T) := fun T => by
      rw [tangleValue, tangleValue, hact, ← hG]
      simp only [MonoidAlgebra.of_apply, MonoidAlgebra.mapDomain_single]
    have hmem : ∀ z : S j, G z ∈ S k := fun z => by
      have h : tangleValue Φ S j (TangleB.box z) = z := congrArg Subtype.val (hval j z)
      have h' := key (TangleB.box z)
      rw [h] at h'
      exact h' ▸ hclosed k _
    refine ⟨(G.comp (S j).toSubalgebra.val.toLinearMap).codRestrict (S k).toSubalgebra.toSubmodule
      hmem, fun T => Subtype.ext (key T)⟩
  obtain ⟨Ψ, hΨ⟩ := Presentation.exists_of_monoidHom (incl := ι) val
    (fun k x => ⟨MonoidAlgebra.of ℂ _ (TangleB.box x),
      (MonoidAlgebra.lift_of _ _).trans (hval k x)⟩)
    (fun k x y h => Subtype.ext (Φ.incl_injective k (congrArg Subtype.val h)))
    (fun k T => Subtype.ext (by
      show tangleValue Φ S (k + 1) T.addStrand = incl k (tangleValue Φ S k T)
      rw [tangleValue, tangleValue, TangleB.relabel_addStrand, Φ.map_addStrand]))
    hann
  exact ⟨ι, Ψ, fun k x => rfl, fun k T => congrArg Subtype.val (hΨ k T)⟩

omit hbox hclosed

section Relabel

variable {L L' : ℕ → Type v} (f : ∀ k, L k → L' k)

/-- Changing labels commutes with adding a string on the left. -/
theorem relabel_addStrandLeft {s : Bool} {a b : ℕ} (T : TangleB L s a b) :
    TangleB.relabel f T.addStrandLeft = (TangleB.relabel f T).addStrandLeft := by
  obtain ⟨w⟩ := T
  exact congrArg (Quot.mk _) (Subtype.ext (TangleB.map_shift_relabel f 1 w.1))

/-- Changing labels commutes with closing the first string around the left. -/
theorem relabel_closeLeft {s : Bool} {a b : ℕ} (T : TangleB L s (a + 1) (b + 1)) :
    TangleB.relabel f T.closeLeft = (TangleB.relabel f T).closeLeft := by
  obtain ⟨w⟩ := T
  refine congrArg (Quot.mk _) (Subtype.ext ?_)
  show (Slice.cap 0 :: (w.1.map (Slice.shift 1) ++ [Slice.cup 0])).map (Slice.relabel f) =
    Slice.cap 0 :: ((w.1.map (Slice.relabel f)).map (Slice.shift 1) ++ [Slice.cup 0])
  rw [List.map_cons, List.map_append, TangleB.map_shift_relabel]
  rfl

/-- Changing labels commutes with closing all strings around the left. -/
theorem relabel_closureLeft {s : Bool} (k : ℕ) (T : TangleB L s k k) :
    TangleB.relabel f (T.closureLeft k) = (TangleB.relabel f T).closureLeft k := by
  obtain ⟨w⟩ := T
  refine congrArg (Quot.mk _) (Subtype.ext ?_)
  show ((List.range k).map Slice.cap ++ (w.1.map (Slice.shift k) ++
      (List.range k).reverse.map Slice.cup)).map (Slice.relabel f) =
    (List.range k).map Slice.cap ++ ((w.1.map (Slice.relabel f)).map (Slice.shift k) ++
      (List.range k).reverse.map Slice.cup)
  simp only [List.map_append, TangleB.map_shift_relabel]
  simp only [List.map_map]
  rfl

/-- Changing labels commutes with closing all strings around the right. -/
theorem relabel_closureRight {s : Bool} :
    ∀ (k : ℕ) (T : TangleB L s k k),
      TangleB.relabel f (T.closureRight k) = (TangleB.relabel f T).closureRight k
  | 0, _ => rfl
  | k + 1, T => by
    show TangleB.relabel f (TangleB.closureRight k T.closeRight) = _
    rw [relabel_closureRight k T.closeRight, TangleB.relabel_closeRight]
    rfl

/-- A map of labels that respects adjoints commutes with the adjoint of tangles. -/
theorem relabel_star [∀ k, InvolutiveStar (L k)] [∀ k, InvolutiveStar (L' k)]
    (hf : ∀ k x, f k (star x) = star (f k x)) {s : Bool} {a b : ℕ} (T : TangleB L s a b) :
    TangleB.relabel f T.star = (TangleB.relabel f T).star := by
  obtain ⟨w, hw, rfl⟩ := T.exists_ofWord
  refine TangleB.ofWord_congr ?_ _ _
  show ((w.map Slice.star).reverse).map _ = ((w.map _).map Slice.star).reverse
  rw [List.map_reverse, List.map_map, List.map_map]
  refine congrArg List.reverse (List.map_congr_left fun g _ => ?_)
  rcases g with ⟨i, c | ⟨j, x⟩⟩
  · rfl
  · exact congrArg (fun y : L' j => ((i, Sum.inr ⟨j, y⟩) : Slice L')) (hf j x)

/-- A string that no slice touches is touched by none after the labels are changed. -/
theorem passWord_relabel :
    ∀ (w : List (Slice L)) (p : ℕ),
      Presentation.straight.passWord (w.map (Slice.relabel f)) p =
        Presentation.straight.passWord w p
  | [], _ => rfl
  | g :: w, p => by
    have h : Presentation.straight.pass (g.relabel f) p = Presentation.straight.pass g p := by
      simp only [Presentation.straight.pass, Slice.pos_relabel, Slice.top_relabel,
        Slice.bot_relabel]
    show (Presentation.straight.pass (g.relabel f) p).bind _ =
      (Presentation.straight.pass g p).bind _
    rw [h]
    exact congrArg _ (funext fun q => passWord_relabel w q)

end Relabel

/-- Changing the basis elements twice is changing them once. -/
theorem mapDomain_mapDomain {G G' G'' : Type*} (f : G → G') (g : G' → G'')
    (x : MonoidAlgebra ℂ G) :
    MonoidAlgebra.mapDomain g (MonoidAlgebra.mapDomain f x) =
      MonoidAlgebra.mapDomain (fun a => g (f a)) x := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb =>
    rw [MonoidAlgebra.mapDomain_add, MonoidAlgebra.mapDomain_add, MonoidAlgebra.mapDomain_add,
      ha, hb]
  | single a c => simp only [MonoidAlgebra.mapDomain_single]

/-- The images of the basis elements of a product with a basis element. -/
theorem mapDomain_mul_single {G G' : Type*} [Monoid G] (f : G → G') (a : G)
    (x : MonoidAlgebra ℂ G) :
    MonoidAlgebra.mapDomain f (x * MonoidAlgebra.of ℂ G a) =
      MonoidAlgebra.mapDomain (fun b => f (b * a)) x := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add b c hb hc =>
    rw [add_mul, MonoidAlgebra.mapDomain_add, MonoidAlgebra.mapDomain_add, hb, hc]
  | single b c =>
    rw [MonoidAlgebra.of_apply, MonoidAlgebra.single_mul_single, mul_one,
      MonoidAlgebra.mapDomain_single, MonoidAlgebra.mapDomain_single]

/-- A scalar is the value of an element of a subalgebra exactly when it is its value in the
algebra, and so is the one chosen. -/
theorem choose_algebraMap_congr {A : Type v} [Ring A] [Algebra ℂ A] [StarRing A]
    [StarModule ℂ A] (R : StarSubalgebra ℂ A) (a : R) (b : A) (hab : (a : A) = b)
    (h : ∃! c : ℂ, algebraMap ℂ A c = b) :
    ∃ h' : ∃! c : ℂ, algebraMap ℂ R c = a, h'.exists.choose = h.exists.choose := by
  have he : ∀ c : ℂ, algebraMap ℂ R c = a ↔ algebraMap ℂ A c = b := fun c => by
    rw [← hab]
    exact Subtype.ext_iff.trans Iff.rfl
  have h' : ∃! c : ℂ, algebraMap ℂ R c = a := (existsUnique_congr he).2 h
  exact ⟨h', h.unique ((he _).1 h'.exists.choose_spec) h.exists.choose_spec⟩

namespace IsRestriction

variable {Φ S} {ι : ∀ k, S k →ₐ[ℂ] S (k + 1)}
  {Ψ : Presentation ℂ (fun k => S k) (fun k => S k) ι} (h : IsRestriction Φ S Ψ)

include h

/-- The value of a combination of tangles is that of the relabelled combination. -/
theorem coe_toFun (k : ℕ) (x : MonoidAlgebra ℂ (TangleB (fun j => S j) false k k)) :
    (Ψ.toFun k x : P k) =
      Φ.toFun k (MonoidAlgebra.mapDomain (TangleB.relabel fun _ => Subtype.val) x) := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, MonoidAlgebra.mapDomain_add, map_add, ← hf, ← hg]; rfl
  | single T c =>
    have e : ∀ {Q : ℕ → Type v} (U : TangleB Q false k k) (d : ℂ),
        MonoidAlgebra.single U d = d • MonoidAlgebra.of ℂ _ U := fun U d => by
      rw [MonoidAlgebra.of_apply, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
    rw [MonoidAlgebra.mapDomain_single, e, map_smul, e, map_smul]
    exact congrArg (c • ·) (h k T)

variable (hΦ : Φ.IsSubfactorPlanarAlgebra)

include hΦ

/-- The partition functions agree. -/
theorem partitionFunction_eq (s : Bool)
    (x : MonoidAlgebra ℂ (TangleB (fun j => S j) s 0 0)) :
    Ψ.partitionFunction s x =
      Φ.partitionFunction s (MonoidAlgebra.mapDomain (TangleB.relabel fun _ => Subtype.val) x) := by
  classical
  have hP := hΦ.isCStar.1
  cases s
  · have hu : ∃! c : ℂ, algebraMap ℂ (P 0) c =
        Φ.toFun 0 (MonoidAlgebra.mapDomain (TangleB.relabel fun _ => Subtype.val) x) := by
      obtain ⟨c, hc⟩ := hP.exists_algebraMap_eq_false (MonoidAlgebra.mapDomain
        (TangleB.relabel fun _ => Subtype.val) x)
      exact ⟨c, hc, fun d hd => hP.algebraMap_injective_zero (hd.trans hc.symm)⟩
    obtain ⟨hu', e⟩ := choose_algebraMap_congr (S 0) (Ψ.toFun 0 x) _ (h.coe_toFun 0 x) hu
    simp only [Presentation.partitionFunction]
    rw [dif_pos hu', dif_pos hu]
    exact e
  · have he : MonoidAlgebra.mapDomain TangleB.addStrandLeft
        (MonoidAlgebra.mapDomain (TangleB.relabel fun _ => Subtype.val) x) =
        MonoidAlgebra.mapDomain (TangleB.relabel fun _ => (Subtype.val : _ → P _))
          (MonoidAlgebra.mapDomain TangleB.addStrandLeft x) := by
      rw [mapDomain_mapDomain, mapDomain_mapDomain]
      exact congrArg (fun g => MonoidAlgebra.mapDomain g x)
        (funext fun T => (relabel_addStrandLeft _ T).symm)
    have hu : ∃! c : ℂ, algebraMap ℂ (P 1) c = Φ.toFun 1
        (MonoidAlgebra.mapDomain TangleB.addStrandLeft
          (MonoidAlgebra.mapDomain (TangleB.relabel fun _ => Subtype.val) x)) := by
      obtain ⟨c, hc⟩ := hP.exists_algebraMap_eq_true (MonoidAlgebra.mapDomain
        (TangleB.relabel fun _ => Subtype.val) x)
      exact ⟨c, hc, fun d hd => hP.algebraMap_injective_one (hd.trans hc.symm)⟩
    have hval := h.coe_toFun 1 (MonoidAlgebra.mapDomain TangleB.addStrandLeft x)
    rw [← he] at hval
    obtain ⟨hu', e⟩ := choose_algebraMap_congr (S 1) _ _ hval hu
    simp only [Presentation.partitionFunction]
    rw [dif_pos hu', dif_pos hu]
    exact e

/-- The value of the partition function on one tangle. -/
theorem partitionFunction_of (s : Bool) (T : TangleB (fun j => S j) s 0 0) :
    Ψ.partitionFunction s (MonoidAlgebra.of ℂ _ T) =
      Φ.partitionFunction s (MonoidAlgebra.of ℂ _ (TangleB.relabel (fun _ => Subtype.val) T)) := by
  rw [h.partitionFunction_eq hΦ, MonoidAlgebra.of_apply, MonoidAlgebra.mapDomain_single]
  rfl

/-- The right traces agree. -/
theorem rightTrace_eq (k : ℕ) (x : S k) : Ψ.rightTrace k x = Φ.rightTrace k x := by
  obtain ⟨y, rfl⟩ := Ψ.surjective k x
  rw [h.coe_toFun, Ψ.rightTrace_toFun, Φ.rightTrace_toFun, h.partitionFunction_eq hΦ,
    mapDomain_mapDomain, mapDomain_mapDomain]
  exact congrArg (fun g => Φ.partitionFunction false (MonoidAlgebra.mapDomain g y))
    (funext fun T => relabel_closureRight _ k T)

/-- The loop parameters agree. -/
theorem loopParameter_eq (s : Bool) : Ψ.loopParameter s = Φ.loopParameter s := by
  show Ψ.partitionFunction s _ = Φ.partitionFunction s _
  rw [h.partitionFunction_of hΦ, TangleB.relabel_closeRight, TangleB.relabel_one]

/-- A restriction is non-degenerate: the trace is faithful. -/
theorem isNondegenerate : Ψ.IsNondegenerate := by
  classical
  have hP := hΦ.isCStar.1
  intro k x hx
  obtain ⟨p, hp⟩ : ∃ p : S k, p = Ψ.toFun k x := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ := Ψ.surjective k (star p)
  have key : ∀ T : TangleB (fun j => S j) false k k,
      Ψ.partitionFunction false (MonoidAlgebra.mapDomain (TangleB.closureRight k)
        (x * MonoidAlgebra.of ℂ _ T)) = 0 := by
    intro T
    obtain ⟨A, hA⟩ := AnnularTangle.exists_act_eq_closure_mul T
    rw [mapDomain_mul_single, show (fun X : TangleB (fun j => S j) false k k =>
        TangleB.closureRight k (X * T)) = A.act from funext fun X => by
          rw [TangleB.closureRight_eq_closure, hA]]
    have hz := hx A
    rw [h.partitionFunction_eq hΦ]
    have e' : (0 : P 0) = Φ.toFun 0 (MonoidAlgebra.mapDomain
        (TangleB.relabel fun _ => Subtype.val) (MonoidAlgebra.mapDomain A.act x)) := by
      rw [← h.coe_toFun, hz]
      rfl
    rw [Φ.partitionFunction_false_congr (x' := (0 : ℂ) • MonoidAlgebra.of ℂ _ 1)
      (by rw [zero_smul, map_zero]; exact e'.symm), hP.partitionFunction_smul, zero_mul]
  have hzero : Ψ.rightTrace k (p * star p) = 0 := by
    rw [← hq, hp, ← map_mul, Ψ.rightTrace_toFun, h.partitionFunction_eq hΦ]
    clear hq
    induction q using MonoidAlgebra.induction_on with
    | of T => rw [← h.partitionFunction_eq hΦ]; exact key T
    | add a b ha hb =>
      rw [mul_add, MonoidAlgebra.mapDomain_add, MonoidAlgebra.mapDomain_add,
        hP.partitionFunction_add, ha, hb, add_zero]
    | smul c a ha =>
      rw [mul_smul_comm, MonoidAlgebra.mapDomain_smul, MonoidAlgebra.mapDomain_smul,
        hP.partitionFunction_smul, ha, mul_zero]
  rw [h.rightTrace_eq hΦ] at hzero
  rw [← hp]
  have := hΦ.isCStar.eq_zero_of_rightTrace_star_mul_self k (star (p : P k))
    (by rw [star_star]; exact hzero)
  exact Subtype.ext (star_eq_zero.1 this)

/-- A restriction has a positive partition function. -/
theorem positive (k : ℕ) (y : MonoidAlgebra ℂ (TangleB (fun j => S j) false k k)) :
    ∃ r : ℝ, 0 ≤ r ∧ Ψ.partitionFunction (shade false k)
      (MonoidAlgebra.mapDomain (TangleB.closureLeft k) (TangleB.starCombination y * y)) =
          (r : ℂ) := by
  have hmap : ∀ z : MonoidAlgebra ℂ (TangleB (fun j => S j) false k k),
      MonoidAlgebra.mapDomain (TangleB.relabel fun _ => (Subtype.val : _ → P _))
        (TangleB.starCombination z) = TangleB.starCombination
        (MonoidAlgebra.mapDomain (TangleB.relabel fun _ => Subtype.val) z) := by
    intro z
    induction z using MonoidAlgebra.induction_linear with
    | zero => simp [TangleB.starCombination_zero]
    | add a b ha hb =>
      rw [TangleB.starCombination_add, MonoidAlgebra.mapDomain_add, MonoidAlgebra.mapDomain_add,
        TangleB.starCombination_add, ha, hb]
    | single T c =>
      rw [TangleB.starCombination_single, MonoidAlgebra.mapDomain_single,
        MonoidAlgebra.mapDomain_single, TangleB.starCombination_single,
        relabel_star (fun _ => Subtype.val) fun _ _ => rfl]
  obtain ⟨r, hr, er⟩ := hΦ.isCStar.2.2.2.2 k
    (MonoidAlgebra.mapDomain (TangleB.relabel fun _ => Subtype.val) y)
  refine ⟨r, hr, ?_⟩
  refine Eq.trans ?_ er
  rw [h.partitionFunction_eq hΦ, ← hmap]
  let R : TangleB (fun j => S j) false k k →* TangleB P false k k :=
    { toFun := TangleB.relabel fun _ => Subtype.val
      map_one' := TangleB.relabel_one _
      map_mul' := TangleB.relabel_mul _ }
  rw [show MonoidAlgebra.mapDomain (TangleB.relabel fun _ => Subtype.val)
        (TangleB.starCombination y) * MonoidAlgebra.mapDomain
        (TangleB.relabel fun _ => Subtype.val) y =
      MonoidAlgebra.mapDomain (TangleB.relabel fun _ => (Subtype.val : _ → P _))
        (TangleB.starCombination y * y) from
      (map_mul (MonoidAlgebra.mapDomainRingHom ℂ R) _ _).symm,
    mapDomain_mapDomain, mapDomain_mapDomain]
  exact congrArg (fun g => Φ.partitionFunction (shade false k)
    (MonoidAlgebra.mapDomain g (TangleB.starCombination y * y)))
    (funext fun T => relabel_closureLeft _ k T)

/-- **A restriction of a subfactor planar algebra is one.** -/
theorem isSubfactorPlanarAlgebra : Ψ.IsSubfactorPlanarAlgebra := by
  classical
  have hP := hΦ.isCStar.1
  have h0 : Module.finrank ℂ (S 0) = 1 := by
    have := hΦ.isCStar.2.1 0
    refine le_antisymm ((Submodule.finrank_le (S 0).toSubalgebra.toSubmodule).trans
      hP.1.le) ?_
    have hne : (1 : P 0) ≠ 0 := fun e => by
      have : Subsingleton (P 0) := subsingleton_of_zero_eq_one e.symm
      simpa [Module.finrank_zero_of_subsingleton] using hP.1
    exact Submodule.one_le_finrank_iff.2 fun e => hne
      ((Submodule.eq_bot_iff (S 0).toSubalgebra.toSubmodule).1 e 1 (one_mem (S 0)))
  have h1 : Module.finrank ℂ (Ψ.straight 1 1) = 1 := by
    have hne : Nontrivial (S 1) := by
      have : Nontrivial (P 1) := nontrivial_of_ne _ _ fun e => hP.2.2.2 (e.trans rfl)
      infer_instance
    have hb : Ψ.straight 1 1 = ⊥ := by
      refine eq_bot_iff.2 (Algebra.adjoin_le ?_)
      rintro y ⟨w, hw, hpass, rfl⟩
      have hmem : (Ψ.toFun 1 (MonoidAlgebra.of ℂ _ (TangleB.ofWord w hw)) : P 1) ∈
          Φ.straight 1 1 := by
        rw [h 1]
        refine Algebra.subset_adjoin ⟨w.map (Slice.relabel fun _ => Subtype.val),
          (valid_map_relabel _).2 hw, fun p hp => ?_, rfl⟩
        rw [passWord_relabel]
        exact hpass p hp
      rw [Subalgebra.eq_bot_of_finrank_one hP.2.1, Algebra.mem_bot] at hmem
      obtain ⟨c, hc⟩ := hmem
      exact Algebra.mem_bot.2 ⟨c, Subtype.ext hc⟩
    rw [hb]
    exact Subalgebra.finrank_bot
  have hstar : ∀ (k : ℕ) (T : TangleB (fun j => S j) false k k),
      Ψ.toFun k (MonoidAlgebra.of ℂ _ T.star) = star (Ψ.toFun k (MonoidAlgebra.of ℂ _ T)) :=
    fun k T => Subtype.ext (by
      rw [StarMemClass.coe_star, h, h, tangleValue, tangleValue,
        relabel_star (fun _ => Subtype.val) fun _ _ => rfl]
      have := hΦ.isCStar.2.2.2.1 k
        (MonoidAlgebra.single (TangleB.relabel (fun _ => Subtype.val) T) 1)
      rwa [TangleB.starCombination_single, map_one] at this)
  have hfin : ∀ k, Module.Finite ℂ (S k) := fun k => by
    have := hΦ.isCStar.2.1 k
    exact FiniteDimensional.finiteDimensional_submodule (S k).toSubalgebra.toSubmodule
  refine ⟨⟨h0, h1⟩, ⟨⟨h0, h1, fun e => hP.2.2.1 ?_, fun e => hP.2.2.2 ?_⟩, hfin, ?_,
    fun k y => Ψ.toFun_starCombination_of_star k (hstar k) y, fun k y => ?_⟩, fun s T => ?_⟩
  · have e' := congrArg (Subtype.val : S 0 → P 0) e
    rwa [h, tangleValue, TangleB.relabel_closeRight, TangleB.relabel_one] at e'
  · have e' := congrArg (Subtype.val : S 1 → P 1) e
    rwa [h, tangleValue, relabel_addStrandLeft, TangleB.relabel_closeRight,
      TangleB.relabel_one] at e'
  · exact h.isNondegenerate hΦ
  · exact h.positive hΦ k y
  · rw [h.partitionFunction_of hΦ, h.partitionFunction_of hΦ, TangleB.relabel_closeRight,
      relabel_closeLeft]
    exact hΦ.isSpherical s _

end IsRestriction

end FarTopology.Subfactor.FreeComposition
