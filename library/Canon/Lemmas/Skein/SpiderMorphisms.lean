/-
Maps of spider operations, and the pre-spider laws of quotients and of linear extensions.
-/
import Canon.Skein.Spider.Basic

/-!
# Pre-spider laws along maps of operations

A map that commutes with the bare strands, the join, the rotations and the stitches commutes with
the middle stitch.  So the laws of a pre-spider pass to operations that map into pre-spiders by
jointly injective maps, and to operations onto which a pre-spider maps surjectively.  The free
pre-spider obeys the laws, and so does the linear extension of a pre-spider.

## Main statements

* `SpiderData.isPreSpider_of_separating`, `SpiderData.isPreSpider_of_surjective`.
* `SpiderData.free_isPreSpider`, `SpiderData.linearExtension_isPreSpider`.
* `LinearSpiderData.quotient_isPreSpider`.
-/

universe u v v₁ w t

namespace SpiderData

variable {S : Type u} [Monoid S] [StarMul S]

/-- A map of web spaces, word by word, commutes with reading webs over equal words. -/
theorem map_recast {Q : SpiderData.{u, v} S} {P : SpiderData.{u, v₁} S} (π : ∀ s, Q.W s → P.W s)
    {s s' : S} (e : Q.W s = Q.W s') (x : Q.W s) (h : s = s') :
    π s' (cast e x) = cast (congrArg P.W h) (π s x) := by
  subst h
  rfl

/-- Operations that map into pre-spiders, by maps that commute with the operations and are
jointly injective, form a pre-spider. -/
theorem isPreSpider_of_separating {ι : Type t} (Q : SpiderData.{u, v} S)
    (P : ι → SpiderData.{u, v₁} S) (π : ∀ i s, Q.W s → (P i).W s)
    (hsep : ∀ s (x y : Q.W s), (∀ i, π i s x = π i s y) → x = y)
    (hbare : ∀ i (a : S), π i _ (Q.bare a) = (P i).bare a)
    (hjoin : ∀ i {a b : S} (x : Q.W a) (y : Q.W b),
      π i _ (Q.join x y) = (P i).join (π i a x) (π i b y))
    (hrot : ∀ i (a b : S) (x : Q.W (a * b)), π i _ (Q.rotate a b x) = (P i).rotate a b (π i _ x))
    (hst : ∀ i (a b : S) (x : Q.W (a * star a * b)),
      π i _ (Q.stitch a b x) = (P i).stitch a b (π i _ x))
    (hP : ∀ i, (P i).IsPreSpider) : Q.IsPreSpider := by
  have hcast : ∀ i {s s' : S} (e : Q.W s = Q.W s') (x : Q.W s) (h : s = s'),
      π i s' (cast e x) = cast (congrArg (P i).W h) (π i s x) :=
    fun i _ _ e x h => map_recast (π i) e x h
  have hheq : ∀ {s s' : S} (_ : s = s') (x : Q.W s) (y : Q.W s'),
      (∀ i, HEq (π i s x) (π i s' y)) → HEq x y := by
    intro s s' h x y hxy
    subst h
    exact heq_of_eq (hsep s x y fun i => eq_of_heq (hxy i))
  have hmid : ∀ i (b a c : S) (x : Q.W (b * (a * star a * c))),
      π i _ (Q.midStitch b a c x) = (P i).midStitch b a c (π i _ x) := by
    intro i b a c x
    simp (disch := simp [mul_assoc]) only [SpiderData.midStitch, hrot, hst, hcast]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a u
    refine hheq (by simp) _ _ fun i => ?_
    rw [hrot]
    exact (hP i).rotate_one_right a _
  · intro a u
    refine hheq (by simp) _ _ fun i => ?_
    rw [hrot]
    exact (hP i).rotate_one_left a _
  · intro a b c u
    refine hheq (mul_assoc b c a) _ _ fun i => ?_
    simp (disch := simp [mul_assoc]) only [hrot, hcast]
    exact (hP i).rotate_rotate_rotate a b c _
  · intro a
    refine hheq (by simp) _ _ fun i => ?_
    simp only [hrot, hbare]
    exact (hP i).rotate_bare a
  · intro a b c u v' x
    refine hheq (mul_assoc a b c) _ _ fun i => ?_
    simp only [hjoin]
    exact (hP i).join_assoc _ _ _
  · intro a u
    refine hheq (by simp) _ _ fun i => ?_
    simp only [hjoin, hbare]
    exact (hP i).join_bare_one _
  · intro a b
    refine hheq (by simp [mul_assoc]) _ _ fun i => ?_
    simp (disch := simp [mul_assoc]) only [hrot, hcast, hjoin, hbare]
    exact (hP i).bare_mul a b
  · intro a b u v'
    refine hsep _ _ _ fun i => ?_
    simp only [hrot, hjoin]
    exact (hP i).rotate_join _ _
  · intro a b c d x
    refine hsep _ _ _ fun i => ?_
    simp (disch := simp [mul_assoc]) only [hst, hcast, hmid]
    exact (hP i).stitch_midStitch a b c d _
  · intro a b u
    refine hsep _ _ _ fun i => ?_
    simp (disch := simp [mul_assoc]) only [hmid, hcast, hjoin, hbare]
    exact (hP i).midStitch_bare_join a b _
  · intro a b c u v'
    refine hsep _ _ _ fun i => ?_
    simp (disch := simp [mul_assoc]) only [hmid, hrot, hcast, hjoin]
    exact (hP i).midStitch_join a b c _ _

/-- Operations onto which a pre-spider maps surjectively, commuting with the operations, form a
pre-spider. -/
theorem isPreSpider_of_surjective (P : SpiderData.{u, v} S) (Q : SpiderData.{u, v₁} S)
    (π : ∀ s, P.W s → Q.W s) (hsurj : ∀ s, Function.Surjective (π s))
    (hbare : ∀ a : S, π _ (P.bare a) = Q.bare a)
    (hjoin : ∀ {a b : S} (x : P.W a) (y : P.W b), π _ (P.join x y) = Q.join (π a x) (π b y))
    (hrot : ∀ (a b : S) (x : P.W (a * b)), π _ (P.rotate a b x) = Q.rotate a b (π _ x))
    (hst : ∀ (a b : S) (x : P.W (a * star a * b)), π _ (P.stitch a b x) = Q.stitch a b (π _ x))
    (hP : P.IsPreSpider) : Q.IsPreSpider := by
  have hcast : ∀ {s s' : S} (e : P.W s = P.W s') (x : P.W s) (h : s = s'),
      π s' (cast e x) = cast (congrArg Q.W h) (π s x) := fun e x h => map_recast π e x h
  have hheq : ∀ {s s' : S} (_ : s = s') {x : P.W s} {y : P.W s'},
      HEq x y → HEq (π s x) (π s' y) := by
    intro s s' h x y hxy
    subst h
    rw [eq_of_heq hxy]
  have hmid : ∀ (b a c : S) (x : P.W (b * (a * star a * c))),
      π _ (P.midStitch b a c x) = Q.midStitch b a c (π _ x) := by
    intro b a c x
    simp (disch := simp [mul_assoc]) only [SpiderData.midStitch, hrot, hst, hcast]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a u
    obtain ⟨u, rfl⟩ := hsurj _ u
    rw [← hrot]
    exact hheq (by simp) (hP.rotate_one_right a u)
  · intro a u
    obtain ⟨u, rfl⟩ := hsurj _ u
    rw [← hrot]
    exact hheq (by simp) (hP.rotate_one_left a u)
  · intro a b c u
    obtain ⟨u, rfl⟩ := hsurj _ u
    have := hheq (mul_assoc b c a) (hP.rotate_rotate_rotate a b c u)
    simp (disch := simp [mul_assoc]) only [hrot, hcast] at this
    exact this
  · intro a
    rw [← hbare, ← hrot, ← hbare]
    exact hheq (by simp) (hP.rotate_bare a)
  · intro a b c u v' x
    obtain ⟨u, rfl⟩ := hsurj _ u
    obtain ⟨v', rfl⟩ := hsurj _ v'
    obtain ⟨x, rfl⟩ := hsurj _ x
    simp only [← hjoin]
    exact hheq (mul_assoc a b c) (hP.join_assoc u v' x)
  · intro a u
    obtain ⟨u, rfl⟩ := hsurj _ u
    rw [← hbare, ← hjoin]
    exact hheq (by simp) (hP.join_bare_one u)
  · intro a b
    have := hheq (by simp [mul_assoc]) (hP.bare_mul a b)
    simp (disch := simp [mul_assoc]) only [hrot, hcast, hjoin, hbare] at this
    exact this
  · intro a b u v'
    obtain ⟨u, rfl⟩ := hsurj _ u
    obtain ⟨v', rfl⟩ := hsurj _ v'
    rw [← hjoin, ← hrot, hP.rotate_join, hjoin]
  · intro a b c d x
    obtain ⟨x, rfl⟩ := hsurj _ x
    have := congrArg (π _) (hP.stitch_midStitch a b c d x)
    simp (disch := simp [mul_assoc]) only [hst, hcast, hmid] at this
    exact this
  · intro a b u
    obtain ⟨u, rfl⟩ := hsurj _ u
    have := congrArg (π _) (hP.midStitch_bare_join a b u)
    simp (disch := simp [mul_assoc]) only [hmid, hcast, hjoin, hbare] at this
    exact this
  · intro a b c u v'
    obtain ⟨u, rfl⟩ := hsurj _ u
    obtain ⟨v', rfl⟩ := hsurj _ v'
    have := congrArg (π _) (hP.midStitch_join a b c u v')
    simp (disch := simp [mul_assoc]) only [hmid, hrot, hcast, hjoin] at this
    exact this

/-- The free pre-spider obeys the laws of a pre-spider. -/
theorem free_isPreSpider (L : S → Type u) : (free L).IsPreSpider :=
  isPreSpider_of_separating (free L)
    (fun i : (D : {D : SpiderData.{u, u} S // D.IsPreSpider}) × (∀ s, L s → D.1.W s) => i.1.1)
    (fun i _ => Quotient.lift (i.1.1.compoundWeb i.2) fun _ _ h => h _ i.2 i.1.2)
    (fun _ x y h => by
      induction x using Quotient.inductionOn
      induction y using Quotient.inductionOn
      exact Quotient.sound fun D ι hD => h ⟨⟨D, hD⟩, ι⟩)
    (fun _ _ => rfl)
    (fun _ _ _ x y => by
      induction x using Quotient.inductionOn
      induction y using Quotient.inductionOn
      rfl)
    (fun _ _ _ x => by induction x using Quotient.inductionOn; rfl)
    (fun _ _ _ x => by induction x using Quotient.inductionOn; rfl)
    fun i => i.1.2

end SpiderData

namespace LinearSpiderData

variable {S : Type u} [Monoid S] [StarMul S] {R : Type w} [CommRing R]

/-- The quotient of a linear pre-spider by an ideal is a linear pre-spider. -/
theorem quotient_isPreSpider (D : LinearSpiderData.{u, v, w} S R) (I : D.Ideal)
    (h : D.toSpiderData.IsPreSpider) : (D.quotient I).toSpiderData.IsPreSpider :=
  SpiderData.isPreSpider_of_surjective D.toSpiderData (D.quotient I).toSpiderData
    (fun _ => Submodule.Quotient.mk) (fun _ => Submodule.Quotient.mk_surjective _)
    (fun _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) h

/-- A web reads over an equal word linearly. -/
theorem cast_add (D : LinearSpiderData.{u, v, w} S R) {s t : S} (h : s = t)
    (e : (D.W s : Type v) = D.W t) (x y : D.W s) :
    cast e (x + y) = cast e x + cast e y := by
  subst h
  rfl

/-- The web zero reads as zero over an equal word. -/
theorem cast_zero (D : LinearSpiderData.{u, v, w} S R) {s t : S} (h : s = t)
    (e : (D.W s : Type v) = D.W t) : cast e (0 : D.W s) = 0 := by
  subst h
  rfl

/-- A scalar multiple reads over an equal word as the scalar multiple. -/
theorem cast_smul (D : LinearSpiderData.{u, v, w} S R) {s t : S} (h : s = t)
    (e : (D.W s : Type v) = D.W t) (r : R) (x : D.W s) :
    cast e (r • x) = r • cast e x := by
  subst h
  rfl

/-- A web is `HEq` to another over an equal word exactly when it reads as it. -/
theorem heq_iff_cast (D : LinearSpiderData.{u, v, w} S R) {s t : S} (h : s = t) (x : D.W s)
    (y : D.W t) : HEq x y ↔ cast (congrArg (fun s => (D.W s : Type v)) h) x = y := by
  subst h
  exact heq_iff_eq

end LinearSpiderData

namespace SpiderData

variable {S : Type u} [Monoid S] [StarMul S] (R : Type w) [CommRing R]

open LinearSpiderData (cast_add cast_zero cast_smul heq_iff_cast)

/-- The basis web of the linear extension given by a web. -/
noncomputable def basisWeb (D : SpiderData.{u, v} S) (s : S) (x : D.W s) :
    (D.linearExtension R).W s :=
  Finsupp.single x 1

/-- A property of the webs of a linear extension that passes to zero, to sums and holds of the
multiples of the basis webs holds of every web. -/
theorem linearExtension_induction {D : SpiderData.{u, v} S} {s : S}
    {P : (D.linearExtension R).W s → Prop} (u : (D.linearExtension R).W s) (zero : P 0)
    (add : ∀ x y, P x → P y → P (x + y))
    (single : ∀ (r : R) (x : D.W s), P (r • basisWeb R D s x)) : P u :=
  Finsupp.induction_linear (motive := P) u zero add fun x r => by
    rw [show (Finsupp.single x r : D.W s →₀ R) = r • Finsupp.single x 1 by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]]
    exact single r x

/-- The linear extension of a pre-spider is a linear pre-spider: the laws are linear or bilinear
in the webs, so they follow from the laws on basis webs. -/
theorem linearExtension_isPreSpider (D : SpiderData.{u, v} S) (hD : D.IsPreSpider) :
    (D.linearExtension R).toSpiderData.IsPreSpider := by
  set E := D.linearExtension R
  have hjoin : ∀ {a b : S} (x : D.W a) (y : D.W b),
      basisWeb R D _ (D.join x y) = E.join a b (basisWeb R D a x) (basisWeb R D b y) := by
    intro a b x y
    show _ = (Finsupp.linearCombination R fun x => Finsupp.lmapDomain R R (D.join x))
      (Finsupp.single x 1) (Finsupp.single y 1)
    rw [Finsupp.linearCombination_single, one_smul]
    exact Finsupp.mapDomain_single.symm
  have hrot : ∀ (a b : S) (x : D.W (a * b)), basisWeb R D _ (D.rotate a b x) = E.rotate a b (basisWeb R D _ x) :=
    fun a b x => Finsupp.mapDomain_single.symm
  have hst : ∀ (a b : S) (x : D.W (a * star a * b)), basisWeb R D _ (D.stitch a b x) = E.stitch a b (basisWeb R D _ x) :=
    fun a b x => Finsupp.mapDomain_single.symm
  have hcast : ∀ {s s' : S} (e : D.W s = D.W s') (x : D.W s) (h : s = s'),
      basisWeb R D s' (cast e x) = cast (congrArg E.toSpiderData.W h) (basisWeb R D s x) := fun e x h =>
    map_recast (Q := D) (P := E.toSpiderData) (basisWeb R D) e x h
  have hheq : ∀ {s s' : S} (_ : s = s') {x : D.W s} {y : D.W s'},
      HEq x y → HEq (basisWeb R D s x) (basisWeb R D s' y) := by
    intro s s' h x y hxy
    subst h
    rw [eq_of_heq hxy]
  have hmid : ∀ (b a c : S) (x : D.W (b * (a * star a * c))),
      basisWeb R D _ (D.midStitch b a c x) = E.toSpiderData.midStitch b a c (basisWeb R D _ x) := by
    intro b a c x
    simp (disch := simp [mul_assoc]) only [SpiderData.midStitch, hrot, hst, hcast]
  have madd : ∀ (b a c : S) (x y : E.W (b * (a * star a * c))),
      E.toSpiderData.midStitch b a c (x + y) =
        (E.toSpiderData.midStitch b a c x : E.W _) + E.toSpiderData.midStitch b a c y := by
    intro b a c x y
    simp (disch := simp [mul_assoc]) only [SpiderData.midStitch, map_add, cast_add E]
  have mzero : ∀ b a c : S,
      E.toSpiderData.midStitch b a c (0 : E.W (b * (a * star a * c))) = (0 : E.W _) := by
    intro b a c
    simp (disch := simp [mul_assoc]) only [SpiderData.midStitch, map_zero, cast_zero E]
  have msmul : ∀ (b a c : S) (r : R) (x : E.W (b * (a * star a * c))),
      E.toSpiderData.midStitch b a c (r • x) =
        r • (E.toSpiderData.midStitch b a c x : E.W _) := by
    intro b a c r x
    simp (disch := simp [mul_assoc]) only [SpiderData.midStitch, map_smul, cast_smul E]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a u
    rw [heq_iff_cast E (by simp)]
    induction u using linearExtension_induction R with
    | zero => simp (disch := simp [mul_assoc]) only [map_zero, cast_zero E]
    | add x y hx hy => simp (disch := simp [mul_assoc]) only [map_add, cast_add E, hx, hy]
    | single r x =>
      simp (disch := simp [mul_assoc]) only [map_smul, cast_smul E]
      rw [← hrot, (heq_iff_cast E (by simp) _ _).1 (hheq (by simp) (hD.rotate_one_right a x))]
  · intro a u
    rw [heq_iff_cast E (by simp)]
    induction u using linearExtension_induction R with
    | zero => simp (disch := simp [mul_assoc]) only [map_zero, cast_zero E]
    | add x y hx hy => simp (disch := simp [mul_assoc]) only [map_add, cast_add E, hx, hy]
    | single r x =>
      simp (disch := simp [mul_assoc]) only [map_smul, cast_smul E]
      rw [← hrot, (heq_iff_cast E (by simp) _ _).1 (hheq (by simp) (hD.rotate_one_left a x))]
  · intro a b c u
    rw [heq_iff_cast E (mul_assoc b c a)]
    induction u using linearExtension_induction R with
    | zero => simp (disch := simp [mul_assoc]) only [map_zero, cast_zero E]
    | add x y hx hy => simp (disch := simp [mul_assoc]) only [map_add, cast_add E, hx, hy]
    | single r x =>
      simp (disch := simp [mul_assoc]) only [map_smul, cast_smul E]
      have := (heq_iff_cast E (mul_assoc b c a) _ _).1
        (hheq (mul_assoc b c a) (hD.rotate_rotate_rotate a b c x))
      simp (disch := simp [mul_assoc]) only [hrot, hcast] at this
      rw [this]
  · intro a
    have := hheq (by simp) (hD.rotate_bare a)
    simp only [hrot] at this
    exact this
  · intro a b c u v' x
    rw [heq_iff_cast E (mul_assoc a b c)]
    induction u using linearExtension_induction R with
    | zero => simp (disch := simp [mul_assoc]) only [map_zero, LinearMap.zero_apply, cast_zero E]
    | add p q hp hq => simp (disch := simp [mul_assoc]) only [map_add, LinearMap.add_apply, cast_add E, hp, hq]
    | single r p =>
      induction v' using linearExtension_induction R with
      | zero => simp (disch := simp [mul_assoc]) only [map_zero, LinearMap.zero_apply, cast_zero E]
      | add y z hy hz => simp (disch := simp [mul_assoc]) only [map_add, LinearMap.add_apply, cast_add E, hy, hz]
      | single r' y =>
        induction x using linearExtension_induction R with
        | zero => simp (disch := simp [mul_assoc]) only [map_zero, cast_zero E]
        | add z z' hz hz' => simp (disch := simp [mul_assoc]) only [map_add, cast_add E, hz, hz']
        | single r'' z =>
          simp (disch := simp [mul_assoc]) only [map_smul, LinearMap.smul_apply, cast_smul E, ← hjoin]
          rw [(heq_iff_cast E (mul_assoc a b c) _ _).1
            (hheq (mul_assoc a b c) (hD.join_assoc p y z))]
  · intro a u
    rw [heq_iff_cast E (by simp)]
    induction u using linearExtension_induction R with
    | zero => simp (disch := simp [mul_assoc]) only [map_zero, LinearMap.zero_apply, cast_zero E]
    | add x y hx hy => simp (disch := simp [mul_assoc]) only [map_add, LinearMap.add_apply, cast_add E, hx, hy]
    | single r x =>
      simp (disch := simp [mul_assoc]) only [map_smul, LinearMap.smul_apply, cast_smul E]
      rw [show (E.bare 1 : E.W _) = basisWeb R D _ (D.bare 1) from rfl, ← hjoin,
        (heq_iff_cast E (by simp) _ _).1 (hheq (by simp) (hD.join_bare_one x))]
  · intro a b
    have := hheq (by simp [mul_assoc]) (hD.bare_mul a b)
    simp (disch := simp [mul_assoc]) only [hrot, hcast, hjoin] at this
    exact this
  · intro a b u v'
    induction u using linearExtension_induction R with
    | zero => simp only [map_zero, LinearMap.zero_apply]
    | add x y hx hy => simp only [map_add, LinearMap.add_apply]; exact congrArg₂ (· + ·) hx hy
    | single r x =>
      induction v' using linearExtension_induction R with
      | zero => simp only [map_zero, LinearMap.zero_apply]
      | add y z hy hz => simp only [map_add, LinearMap.add_apply]; exact congrArg₂ (· + ·) hy hz
      | single r' y =>
        simp only [map_smul, LinearMap.smul_apply, ← hjoin, ← hrot, hD.rotate_join]
        exact smul_comm _ _ _
  · intro a b c d u
    induction u using linearExtension_induction R with
    | zero => simp (disch := simp [mul_assoc]) only [map_zero, cast_zero E, mzero]
    | add x y hx hy => simp (disch := simp [mul_assoc]) only [map_add, cast_add E, madd]; exact congrArg₂ (· + ·) hx hy
    | single r x =>
      simp (disch := simp [mul_assoc]) only [map_smul, cast_smul E, msmul]
      have := congrArg (basisWeb R D _) (hD.stitch_midStitch a b c d x)
      simp (disch := simp [mul_assoc]) only [hst, hcast, hmid] at this
      rw [this]
  · intro a b u
    induction u using linearExtension_induction R with
    | zero => simp (disch := simp [mul_assoc]) only [map_zero, cast_zero E, mzero]
    | add x y hx hy => simp (disch := simp [mul_assoc]) only [map_add, cast_add E, madd, hx, hy]
    | single r x =>
      simp (disch := simp [mul_assoc]) only [map_smul, cast_smul E, msmul]
      have := congrArg (basisWeb R D _) (hD.midStitch_bare_join a b x)
      simp (disch := simp [mul_assoc]) only [hmid, hcast, hjoin] at this
      rw [show (E.bare a : E.W _) = basisWeb R D _ (D.bare a) from rfl, this]
  · intro a b c u v'
    induction u using linearExtension_induction R with
    | zero => simp (disch := simp [mul_assoc]) only [map_zero, LinearMap.zero_apply, cast_zero E, mzero]
    | add x y hx hy => simp (disch := simp [mul_assoc]) only [map_add, LinearMap.add_apply, cast_add E, madd, hx, hy]
    | single r x =>
      induction v' using linearExtension_induction R with
      | zero => simp (disch := simp [mul_assoc]) only [map_zero, LinearMap.zero_apply, cast_zero E, mzero]
      | add y z hy hz => simp (disch := simp [mul_assoc]) only [map_add, LinearMap.add_apply, cast_add E, madd, hy, hz]
      | single r' y =>
        simp (disch := simp [mul_assoc]) only [map_smul, LinearMap.smul_apply, cast_smul E, msmul]
        have := congrArg (basisWeb R D _) (hD.midStitch_join a b c x y)
        simp (disch := simp [mul_assoc]) only [hmid, hrot, hcast, hjoin] at this
        rw [this]
        exact smul_comm _ _ _

end SpiderData

namespace LinearSpiderData

/-- The free linear pre-spider obeys the laws of a pre-spider. -/
theorem free_isPreSpider {S : Type u} [Monoid S] [StarMul S] (R : Type w) [CommRing R]
    (L : S → Type u) : (free R L).toSpiderData.IsPreSpider :=
  SpiderData.linearExtension_isPreSpider R _ (SpiderData.free_isPreSpider L)

end LinearSpiderData
