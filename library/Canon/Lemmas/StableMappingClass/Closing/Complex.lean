/-
Ungraded chain complexes of abelian groups, cones and totalisations, element by element.
-/
import Mathlib.Algebra.DirectSum.Basic
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.NatInt
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Group.Pi.Lemmas
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Tactic.Abel

/-!
# Ungraded complexes for the capping resolution

An abelian group with an endomorphism of square zero, maps of these, the mapping cone, and the
totalisation of a sequence `V 0 ← V 1 ← …` of complexes with `φ ∘ φ = 0`.  A map is a
quasi-isomorphism when its cone is acyclic.  Acyclicity follows from a contraction, from a
contraction up to terms that lower a filtration, or level by level in a totalisation.
-/

noncomputable section

namespace StableMappingClass.Closing

open DirectSum

/-- An abelian group with a differential of square zero. -/
structure Cx where
  /-- The underlying group. -/
  carrier : Type
  /-- Its structure of abelian group. -/
  [grp : AddCommGroup carrier]
  /-- The differential. -/
  d : carrier →+ carrier
  d_d : ∀ x, d (d x) = 0

instance instCarrierAddCommGroup (A : Cx) : AddCommGroup A.carrier := A.grp

namespace Cx

instance : CoeSort Cx Type := ⟨Cx.carrier⟩

/-- A map of complexes. -/
@[ext]
structure Hom (A B : Cx) where
  /-- The map of groups. -/
  f : A →+ B
  comm : ∀ x, f (A.d x) = B.d (f x)

/-- The identity map of a complex. -/
@[simps]
def Hom.id (A : Cx) : Hom A A := ⟨AddMonoidHom.id _, fun _ => rfl⟩

/-- The composition of maps of complexes. -/
@[simps]
def Hom.comp {A B C : Cx} (g : Hom B C) (f : Hom A B) : Hom A C :=
  ⟨g.f.comp f.f, fun x => by simp [f.comm, g.comm]⟩

/-- A group with zero differential. -/
abbrev ofGroup (M : Type) [AddCommGroup M] : Cx where
  carrier := M
  d := 0
  d_d _ := rfl

/-- A map of groups as a map of complexes with zero differential. -/
@[simps]
def ofGroupHom {M N : Type} [AddCommGroup M] [AddCommGroup N] (f : M →+ N) :
    Hom (ofGroup M) (ofGroup N) := ⟨f, fun _ => map_zero f⟩

/-- Every cycle is a boundary. -/
def Acyclic (A : Cx) : Prop := ∀ z, A.d z = 0 → ∃ w, A.d w = z

/-- The mapping cone, `d (a, b) = (-d a, f a + d b)`. -/
abbrev cone {A B : Cx} (f : Hom A B) : Cx where
  carrier := A × B
  d := ((-A.d).comp (AddMonoidHom.fst _ _)).prod
    (f.f.comp (AddMonoidHom.fst _ _) + B.d.comp (AddMonoidHom.snd _ _))
  d_d x := by
    simp [A.d_d, B.d_d, map_add, f.comm]

/-- The differential of a cone. -/
@[simp]
theorem cone_d {A B : Cx} (f : Hom A B) (a : A) (b : B) :
    (cone f).d ((a, b) : A × B) = ((-A.d a, f.f a + B.d b) : A × B) := rfl

/-- The product of a family of complexes, componentwise. -/
abbrev pi {ι : Type} (A : ι → Cx) : Cx where
  carrier := ∀ i, A i
  d := AddMonoidHom.pi fun i => (A i).d.comp (Pi.evalAddMonoidHom _ i)
  d_d x := funext fun i => (A i).d_d (x i)

/-- A quasi-isomorphism: its cone is acyclic. -/
def Qis {A B : Cx} (f : Hom A B) : Prop := Acyclic (cone f)

/-- Injectivity on homology. -/
theorem Qis.injective {A B : Cx} {f : Hom A B} (h : Qis f) (a : A) (ha : A.d a = 0)
    (b : B) (hb : B.d b = f.f a) : ∃ a', A.d a' = a := by
  obtain ⟨⟨u, v⟩, huv⟩ := h ((a, -b) : A × B) (by simp [ha, hb])
  have h1 : -A.d u = a := congrArg Prod.fst huv
  exact ⟨-u, by simpa using h1⟩

/-- Surjectivity on homology. -/
theorem Qis.surjective {A B : Cx} {f : Hom A B} (h : Qis f) (b : B) (hb : B.d b = 0) :
    ∃ a, A.d a = 0 ∧ ∃ w, f.f a + B.d w = b := by
  obtain ⟨⟨u, v⟩, huv⟩ := h ((0, b) : A × B) (by simp [hb])
  have h1 : -A.d u = 0 := congrArg Prod.fst huv
  exact ⟨u, neg_eq_zero.1 h1, v, congrArg Prod.snd huv⟩

/-- A map bijective on homology is a quasi-isomorphism. -/
theorem Qis.mk {A B : Cx} {f : Hom A B}
    (hinj : ∀ a, A.d a = 0 → ∀ b, B.d b = f.f a → ∃ a', A.d a' = a)
    (hsurj : ∀ b, B.d b = 0 → ∃ a, A.d a = 0 ∧ ∃ w, f.f a + B.d w = b) : Qis f := by
  rintro ⟨a, b⟩ h
  have h1 : -A.d a = 0 := congrArg Prod.fst h
  have h2 : f.f a + B.d b = 0 := congrArg Prod.snd h
  obtain ⟨a', ha'⟩ := hinj a (neg_eq_zero.1 h1) (-b) (by
    rw [map_neg, neg_eq_iff_add_eq_zero, add_comm]; exact h2)
  obtain ⟨a'', ha'', w, hw⟩ := hsurj (b + f.f a') (by
    rw [map_add, ← f.comm, ha', add_comm]; exact h2)
  refine ⟨((a'' - a', w) : A × B), Prod.ext ?_ ?_⟩
  · change -A.d (a'' - a') = a
    simp [ha'', ha']
  · change f.f (a'' - a') + B.d w = b
    rw [map_sub, sub_add_eq_add_sub, hw, add_sub_cancel_right]

/-- Quasi-isomorphisms compose. -/
theorem Qis.comp {A B C : Cx} {g : Hom B C} {f : Hom A B} (hg : Qis g) (hf : Qis f) :
    Qis (g.comp f) := by
  refine Qis.mk (fun a ha c hc => ?_) fun c hc => ?_
  · obtain ⟨b, hb⟩ := hg.injective (f.f a) (by rw [← f.comm, ha, map_zero]) c (by simpa using hc)
    exact hf.injective a ha b hb
  · obtain ⟨b, hb, w, hw⟩ := hg.surjective c hc
    obtain ⟨a, ha, v, hv⟩ := hf.surjective b hb
    refine ⟨a, ha, g.f v + w, ?_⟩
    rw [← hw, ← hv]
    simp [map_add, g.comm, add_assoc]

/-- If a composite and its second map are quasi-isomorphisms, so is the first. -/
theorem Qis.of_comp_left {A B C : Cx} {g : Hom B C} {f : Hom A B} (hg : Qis g)
    (hgf : Qis (g.comp f)) : Qis f := by
  refine Qis.mk (fun a ha b hb => hgf.injective a ha (g.f b) ?_) fun b hb => ?_
  · simp [← g.comm, hb]
  · obtain ⟨a, ha, w, hw⟩ := hgf.surjective (g.f b) (by rw [← g.comm, hb, map_zero])
    obtain ⟨v, hv⟩ := hg.injective (b - f.f a) (by simp [← f.comm, ha, hb]) w (by
      simp only [Hom.comp_f, AddMonoidHom.comp_apply] at hw
      rw [map_sub, ← hw, add_sub_cancel_left])
    exact ⟨a, ha, v, by rw [hv]; abel⟩

/-- If a composite and its first map are quasi-isomorphisms, so is the second. -/
theorem Qis.of_comp_right {A B C : Cx} {g : Hom B C} {f : Hom A B} (hf : Qis f)
    (hgf : Qis (g.comp f)) : Qis g := by
  refine Qis.mk (fun b hb c hc => ?_) fun c hc => ?_
  · obtain ⟨a, ha, w, hw⟩ := hf.surjective b hb
    have : g.f (f.f a) = C.d (c - g.f w) := by
      rw [map_sub, hc, ← g.comm, ← map_sub, ← hw, add_sub_cancel_right]
    obtain ⟨a', ha'⟩ := hgf.injective a ha (c - g.f w) this.symm
    exact ⟨f.f a' + w, by rw [map_add, ← f.comm, ha', hw]⟩
  · obtain ⟨a, ha, w, hw⟩ := hgf.surjective c hc
    exact ⟨f.f a, by rw [← f.comm, ha, map_zero], w, hw⟩

/-- A complex quasi-isomorphic to an acyclic one is acyclic. -/
theorem Qis.acyclic_left {A B : Cx} {f : Hom A B} (h : Qis f) (hB : Acyclic B) : Acyclic A :=
  fun a ha => by
    obtain ⟨b, hb⟩ := hB (f.f a) (by rw [← f.comm, ha, map_zero])
    exact h.injective a ha b hb

/-- A complex receiving a quasi-isomorphism from an acyclic one is acyclic. -/
theorem Qis.acyclic_right {A B : Cx} {f : Hom A B} (h : Qis f) (hA : Acyclic A) : Acyclic B :=
  fun b hb => by
    obtain ⟨a, ha, w, hw⟩ := h.surjective b hb
    obtain ⟨a', rfl⟩ := hA a ha
    exact ⟨f.f a' + w, by rw [map_add, ← f.comm, hw]⟩

/-- A bijective map of complexes is a quasi-isomorphism. -/
theorem Qis.of_bijective {A B : Cx} {f : Hom A B} (hf : Function.Bijective f.f) : Qis f := by
  refine Qis.mk (fun a _ b hb => ?_) fun b hb => ?_
  · obtain ⟨a', rfl⟩ := hf.2 b
    exact ⟨a', hf.1 ((f.comm a').trans hb)⟩
  · obtain ⟨a, rfl⟩ := hf.2 b
    exact ⟨a, hf.1 (by rw [f.comm, hb, map_zero]), 0, by simp⟩

/-- A contraction makes a complex acyclic. -/
theorem acyclic_of_contraction {A : Cx} (H : A →+ A) (h : ∀ x, A.d (H x) + H (A.d x) = x) :
    Acyclic A := fun z hz => ⟨H z, by simpa [hz] using h z⟩

/-- A contraction up to terms that lower a filtration makes a complex acyclic. -/
theorem acyclic_of_contraction_filtered {A : Cx} (H : A →+ A) (F : ℕ → AddSubgroup A)
    (hF : ∀ x, ∃ n, x ∈ F n) (h0 : ∀ x ∈ F 0, A.d (H x) + H (A.d x) = x)
    (hsucc : ∀ n, ∀ x ∈ F (n + 1), x - (A.d (H x) + H (A.d x)) ∈ F n) : Acyclic A := by
  intro z hz
  obtain ⟨n, hn⟩ := hF z
  induction n generalizing z with
  | zero => exact ⟨H z, by simpa [hz] using h0 z hn⟩
  | succ n ih =>
    have h := hsucc n z hn
    rw [hz, map_zero, add_zero] at h
    obtain ⟨w, hw⟩ := ih (z - A.d (H z)) (by simp [hz, A.d_d]) h
    exact ⟨w + H z, by rw [map_add, hw, sub_add_cancel]⟩

end Cx

/-- A sequence of complexes with maps downwards composing to zero. -/
structure Ladder where
  /-- The complexes. -/
  V : ℕ → Cx
  /-- The maps downwards. -/
  φ : ∀ p, Cx.Hom (V (p + 1)) (V p)
  φ_φ : ∀ p x, (φ p).f ((φ (p + 1)).f x) = 0

namespace Ladder

/-- A map of sequences of complexes. -/
structure Hom (L L' : Ladder) where
  /-- The maps level by level. -/
  f : ∀ p, Cx.Hom (L.V p) (L'.V p)
  comm : ∀ p x, (f p).f ((L.φ p).f x) = (L'.φ p).f ((f (p + 1)).f x)

/-- The map downwards from level `p`, zero from level `0`. -/
def down (L : Ladder) : ∀ p, (L.V p) →+ ⨁ q, (L.V q : Type)
  | 0 => 0
  | p + 1 => (DirectSum.of (fun q => (L.V q : Type)) p).comp (L.φ p).f

/-- The differential of the totalisation. -/
def totD (L : Ladder) : (⨁ q, (L.V q : Type)) →+ ⨁ q, (L.V q : Type) :=
  DirectSum.toAddMonoid fun p =>
    (DirectSum.of (fun q => (L.V q : Type)) p).comp (((-1 : ℤ) ^ p) • (L.V p).d) + L.down p

/-- The totalisation, with `d v = (-1) ^ p • d v + φ v` at level `p`. -/
@[reducible]
def tot (L : Ladder) : Cx where
  carrier := ⨁ q, (L.V q : Type)
  d := L.totD
  d_d x := by
    induction x using DirectSum.induction_on with
    | zero => simp
    | add a b ha hb => simp [map_add, ha, hb]
    | of p v =>
      rcases p with _ | _ | p <;>
      simp [totD, down, map_zsmul, Cx.d_d, L.φ_φ, (L.φ _).comm, pow_succ]

/-- The element of level `p` in the totalisation. -/
def inc (L : Ladder) (p : ℕ) : L.V p →+ L.tot := DirectSum.of (fun q => (L.V q : Type)) p

/-- The differential on level zero. -/
theorem tot_d_inc_zero (L : Ladder) (v : L.V 0) :
    L.tot.d (L.inc 0 v) = L.inc 0 ((L.V 0).d v) := by
  change L.totD (DirectSum.of _ 0 v) = DirectSum.of _ 0 ((L.V 0).d v)
  simp [totD, down]

/-- The differential on a positive level. -/
theorem tot_d_inc_succ (L : Ladder) (p : ℕ) (v : L.V (p + 1)) :
    L.tot.d (L.inc (p + 1) v) =
      L.inc (p + 1) ((-1 : ℤ) ^ (p + 1) • (L.V (p + 1)).d v) + L.inc p ((L.φ p).f v) := by
  change L.totD (DirectSum.of _ (p + 1) v) = _
  simp [totD, down, inc, map_zsmul]

/-- The map of totalisations of a map of sequences. -/
def Hom.tot {L L' : Ladder} (g : Hom L L') : Cx.Hom L.tot L'.tot where
  f := DirectSum.map fun p => (g.f p).f
  comm x := by
    induction x using DirectSum.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | of p v =>
      rcases p with _ | p
      · simp [Ladder.totD, Ladder.down, (g.f 0).comm]
      · simp [Ladder.totD, Ladder.down, map_zsmul, (g.f (p + 1)).comm, g.comm]

/-- The totalised map on level `p`. -/
@[simp]
theorem Hom.tot_inc {L L' : Ladder} (g : Hom L L') (p : ℕ) (v : L.V p) :
    g.tot.f (L.inc p v) = L'.inc p ((g.f p).f v) := DirectSum.map_of _ _ _

/-- The component at level `n` of a differential. -/
theorem totD_apply (L : Ladder) (x : L.tot) (n : ℕ) :
    L.totD x n = ((-1 : ℤ) ^ n) • (L.V n).d (x n) + (L.φ n).f (x (n + 1)) := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, DirectSum.add_apply, ha, hb, smul_add]; abel
  | of p v =>
    rcases p with _ | p
    · rcases n with _ | n <;> simp [totD, down, DirectSum.of_eq_of_ne]
    · by_cases h1 : p + 1 = n
      · subst h1
        simp [totD, down, DirectSum.of_eq_of_ne, ← map_zsmul]
      · by_cases h2 : p = n
        · subst h2
          simp [totD, down, DirectSum.of_eq_of_ne, ← map_zsmul]
        · simp [totD, down, DirectSum.of_eq_of_ne, ← map_zsmul, Ne.symm h1, Ne.symm h2]

/-- Totalising a sequence of acyclic complexes gives an acyclic complex. -/
theorem tot_acyclic (L : Ladder) (h : ∀ p, (L.V p).Acyclic) : L.tot.Acyclic := by
  classical
  intro z hz
  suffices H : ∀ n, ∀ z : L.tot, L.totD z = 0 → (∀ p, n ≤ p → z p = 0) →
      ∃ w, L.totD w = z by
    refine H ((DFinsupp.support z).sup id + 1) z hz fun p hp => ?_
    by_contra hne
    exact absurd (Finset.le_sup (f := id) (DFinsupp.mem_support_iff.2 hne)) (by simp; omega)
  intro n
  induction n with
  | zero =>
    intro z _ hz0
    exact ⟨0, (map_zero _).trans (DFinsupp.ext fun p => (hz0 p (Nat.zero_le p)).symm)⟩
  | succ n ih =>
    intro z hz hz0
    have key := L.totD_apply z n
    rw [hz, hz0 (n + 1) le_rfl, map_zero, add_zero] at key
    obtain ⟨w, hw⟩ := h n (z n) (by
      rcases neg_one_pow_eq_or ℤ n with hs | hs <;> simpa [hs] using key.symm)
    let u : L.tot := L.inc n ((-1 : ℤ) ^ n • w)
    have u0 : u n = (-1 : ℤ) ^ n • w := DirectSum.of_eq_same _ _
    have u1 : ∀ p, n < p → u p = 0 := fun p hp => DirectSum.of_eq_of_ne _ _ _ hp.ne'
    have hn : L.totD u n = z n := by
      rw [totD_apply, u0, u1 _ n.lt_succ_self, map_zero, add_zero, map_zsmul, smul_smul,
        ← mul_pow, hw]
      simp
    have hne : ∀ p, n < p → L.totD u p = 0 := fun p hp => by
      rw [totD_apply, u1 p hp, u1 _ (hp.trans p.lt_succ_self)]
      simp
    obtain ⟨w', hw'⟩ := ih (z - L.totD u)
      (by rw [map_sub, hz, L.tot.d_d u, sub_zero]) fun p hp => by
      rcases eq_or_lt_of_le hp with rfl | hlt
      · simp [hn]
      · simp [hne p hlt, hz0 p hlt]
    exact ⟨w' + u, by rw [map_add, hw', sub_add_cancel]⟩

/-- The cones of a map of sequences, level by level. -/
@[reducible]
def coneLadder {L L' : Ladder} (g : Hom L L') : Ladder where
  V p := Cx.cone (g.f p)
  φ p :=
    { f := (L.φ p).f.prodMap (L'.φ p).f
      comm := fun x => by
        obtain ⟨a, b⟩ := x
        refine Prod.ext ?_ ?_
        · change (L.φ p).f (-(L.V (p + 1)).d a) = -(L.V p).d ((L.φ p).f a)
          rw [map_neg, (L.φ p).comm]
        · change (L'.φ p).f ((g.f (p + 1)).f a + (L'.V (p + 1)).d b) = _
          rw [map_add, ← g.comm, (L'.φ p).comm]
          rfl }
  φ_φ p x := Prod.ext (L.φ_φ p x.1) (L'.φ_φ p x.2)

/-- The sign at level `p`. -/
private def σ (L : Ladder) (p : ℕ) : L.V p →+ L.V p :=
  DistribSMul.toAddMonoidHom (L.V p) ((-1 : ℤ) ^ p)

/-- The comparison from the totalised cone to the cone of the totalisation. -/
def totConeHomAux {L L' : Ladder} (g : Hom L L') :
    (coneLadder g).tot →+ L.tot.carrier × L'.tot.carrier :=
  DirectSum.toAddMonoid fun p =>
    (((L.inc p).comp (σ L p)).comp (AddMonoidHom.fst _ _)).prod
      ((L'.inc p).comp (AddMonoidHom.snd _ _))

/-- The inverse comparison. -/
def totConeInv {L L' : Ladder} (g : Hom L L') :
    L.tot.carrier × L'.tot.carrier →+ (coneLadder g).tot :=
  (DirectSum.toAddMonoid fun p =>
    ((coneLadder g).inc p).comp ((AddMonoidHom.inl _ _).comp (σ L p))).coprod
  (DirectSum.toAddMonoid fun p => ((coneLadder g).inc p).comp (AddMonoidHom.inr _ _))

/-- The totalised cone maps to the cone of the totalisation. -/
def totConeHom {L L' : Ladder} (g : Hom L L') :
    Cx.Hom (coneLadder g).tot (Cx.cone g.tot) where
  f := totConeHomAux g
  comm x := by
    change totConeHomAux g ((coneLadder g).totD x) =
      (-L.totD (totConeHomAux g x).1,
        g.tot.f (totConeHomAux g x).1 + L'.totD (totConeHomAux g x).2)
    induction x using DirectSum.induction_on with
    | zero => simp [Prod.ext_iff]
    | add a b ha hb =>
      simp only [map_add, ha, hb, Prod.fst_add, Prod.snd_add, Prod.mk_add_mk]
      refine Prod.ext ?_ ?_ <;> simp only [neg_add]
      abel
    | of p v =>
      rcases p with _ | p
      · simp [totConeHomAux, σ, totD, down, inc, Hom.tot]
      · refine Prod.ext ?_ ?_ <;>
          simp [totConeHomAux, σ, totD, down, inc, Hom.tot, map_zsmul, smul_smul, pow_succ,
              ← mul_pow]
        abel

/-- The comparison of the totalised cone with the cone of the totalisation is bijective. -/
theorem totConeHom_qis {L L' : Ladder} (g : Hom L L') : Cx.Qis (totConeHom g) := by
  have hσ : ∀ p a, σ L p (σ L p a) = a := fun p a => by
    simp [σ, smul_smul, ← mul_pow]
  have left : ∀ x, totConeInv g (totConeHomAux g x) = x := fun x => by
    induction x using DirectSum.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | of p v =>
      simp only [totConeHomAux, totConeInv, DirectSum.toAddMonoid_of, AddMonoidHom.prod_apply,
          AddMonoidHom.comp_apply,
        AddMonoidHom.coprod_apply, inc, AddMonoidHom.coe_fst, AddMonoidHom.coe_snd, hσ]
      rw [← map_add]
      simp
  have right : ∀ y, totConeHomAux g (totConeInv g y) = y := fun y => by
    obtain ⟨a, b⟩ := y
    have ha :
        totConeHomAux g (totConeInv g ((a, 0) : L.tot.carrier × L'.tot.carrier)) = (a, 0) := by
      induction a using DirectSum.induction_on with
      | zero => rw [Prod.mk_zero_zero, map_zero, map_zero]
      | add u v hu hv =>
        rw [show (((u + v), 0) : L.tot.carrier × L'.tot.carrier) = (u, 0) + (v, 0) by simp,
          map_add, map_add, hu, hv]
      | of p v => simp [totConeHomAux, totConeInv, inc, hσ]
    have hb :
        totConeHomAux g (totConeInv g ((0, b) : L.tot.carrier × L'.tot.carrier)) = (0, b) := by
      induction b using DirectSum.induction_on with
      | zero => rw [Prod.mk_zero_zero, map_zero, map_zero]
      | add u v hu hv =>
        rw [show ((0, (u + v)) : L.tot.carrier × L'.tot.carrier) = (0, u) + (0, v) by simp,
          map_add, map_add, hu, hv]
      | of p v => simp [totConeHomAux, totConeInv, inc]
    rw [show ((a, b) : L.tot.carrier × L'.tot.carrier) = (a, 0) + (0, b) by simp, map_add,
      map_add, ha, hb]
  exact Cx.Qis.of_bijective
    ⟨Function.LeftInverse.injective left, Function.RightInverse.surjective right⟩

/-- The totalised cone is acyclic exactly when the totalised map is a quasi-isomorphism. -/
theorem tot_cone_acyclic_iff {L L' : Ladder} (g : Hom L L') :
    (coneLadder g).tot.Acyclic ↔ Cx.Qis g.tot :=
  ⟨(totConeHom_qis g).acyclic_right, (totConeHom_qis g).acyclic_left⟩

/-- A map on level zero killing the image of level one extends to the totalisation. -/
def aug (L : Ladder) {B : Cx} (e : Cx.Hom (L.V 0) B) (he : ∀ x, e.f ((L.φ 0).f x) = 0) :
    Cx.Hom L.tot B where
  f := DirectSum.toAddMonoid fun p => match p with
    | 0 => e.f
    | _ + 1 => 0
  comm x := by
    induction x using DirectSum.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | of p v =>
      rcases p with _ | _ | p <;> simp [totD, down, e.comm, he, map_zsmul]

/-- The augmentation on level zero. -/
theorem aug_inc_zero (L : Ladder) {B : Cx} (e : Cx.Hom (L.V 0) B)
    (he : ∀ x, e.f ((L.φ 0).f x) = 0) (v : L.V 0) : (L.aug e he).f (L.inc 0 v) = e.f v :=
  DirectSum.toAddMonoid_of _ _ _

/-- The augmentation on positive levels. -/
theorem aug_inc_succ (L : Ladder) {B : Cx} (e : Cx.Hom (L.V 0) B)
    (he : ∀ x, e.f ((L.φ 0).f x) = 0) (p : ℕ) (v : L.V (p + 1)) :
    (L.aug e he).f (L.inc (p + 1) v) = 0 :=
  DirectSum.toAddMonoid_of _ _ _

/-- A map of sequences that is a quasi-isomorphism at each level is one on totalisations. -/
theorem Hom.tot_qis {L L' : Ladder} (g : Hom L L') (h : ∀ p, Cx.Qis (g.f p)) : Cx.Qis g.tot :=
  (tot_cone_acyclic_iff g).1 ((coneLadder g).tot_acyclic h)

end Ladder

end StableMappingClass.Closing
