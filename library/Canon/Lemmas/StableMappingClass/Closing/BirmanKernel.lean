/-
The kernel of filling the last hole of a holed surface.
-/
import Canon.Lemmas.GroupTheory.SurfaceWordAutomorphisms
import Canon.Lemmas.StableMappingClass.Closing.DiscSystem
import Canon.Lemmas.StableMappingClass.Closing.NormalForm
import Canon.Lemmas.StableMappingClass.Closing.Push.Fill
import Canon.Lemmas.Surface.PointPush.PantsGroup

/-!
# The kernel of filling the last hole

Gluing a one-holed torus on every hole but the last puts the surface of genus `g` with `m + 1`
holes in the one of genus `g + m` with one hole; the loop of the last hole goes to the inverse of
the relator.  An element killed by filling the last hole, with trivial loop, becomes an
automorphism fixing the relator that is trivial modulo it.  So it is a power of the twist of the
last hole as soon as such automorphisms are conjugations by powers of the relator.

## Main definitions

* `StableMappingClass.Closing.toriGlue`: the embedding of the groups.
* `StableMappingClass.Closing.TwistKernel`: the property of the surface with one hole used here.

## Main results

* `StableMappingClass.Closing.exists_eq_holeTwist_zpow`: the kernel with trivial loop.
-/

open Surface Surface.Johnson
open scoped commutatorElement

noncomputable section

namespace StableMappingClass.Closing

variable {g m p : ℕ}

/-- Every automorphism fixing the relator of genus `g` that is trivial modulo the relator is the
conjugation by a power of it. -/
def TwistKernel (g : ℕ) : Prop :=
  ∀ θ ∈ wordStabilizer g, (∀ x, θ x * x⁻¹ ∈ Subgroup.normalClosure {surfaceRelator g}) →
    ∃ n : ℤ, θ = MulAut.conj (surfaceRelator g ^ n)

variable (g m) in
/-- The handles of the holed surface inside the surface with tori glued. -/
def keptHandle : Fin g ⊕ Fin g → FreeGroup (Fin (g + m) ⊕ Fin (g + m)) :=
  Sum.elim (fun i => genA (Fin.castAdd m i)) fun i => genB (Fin.castAdd m i)

variable (g) in
/-- The commutator of the torus glued on the hole `j`. -/
def torusLoop (j : Fin m) : FreeGroup (Fin (g + m) ⊕ Fin (g + m)) :=
  ⁅genA (Fin.natAdd g j), genB (Fin.natAdd g j)⁆

/-- The relator of the surface with tori glued. -/
theorem surfaceRelator_add :
    surfaceRelator (g + m) = FreeGroup.lift (keptHandle g m) (surfaceRelator g) *
      (List.ofFn (torusLoop g (m := m))).prod := by
  rw [surfaceRelator, List.ofFn_add, List.prod_append, surfaceRelator, map_list_prod, List.map_ofFn]
  congr 2


variable (g m) in
/-- The values on the holes of gluing tori. -/
def toriValue : Fin (m + 1) → FreeGroup (Fin (g + m) ⊕ Fin (g + m)) :=
  Fin.lastCases (surfaceRelator (g + m))⁻¹ (torusLoop g)

variable (g m) in
/-- Gluing tori on all holes but the last. -/
def toriGlue : holedGroup g m →* FreeGroup (Fin (g + m) ⊕ Fin (g + m)) :=
  liftHom (keptHandle g m) (toriValue g m)

/-- On the loops of the holes. -/
theorem toriGlue_circle (j : Fin (m + 1)) : toriGlue g m (circle g m j) = toriValue g m j := by
  refine liftHom_circle _ _ ?_ j
  rw [List.ofFn_succ', List.concat_eq_append, List.prod_append, List.prod_singleton]
  simp [toriValue, surfaceRelator_add]

/-- The loop of the last hole is the inverse of the relator. -/
theorem toriGlue_circle_last :
    toriGlue g m (circle g m (Fin.last m)) = (surfaceRelator (g + m))⁻¹ := by
  simp [toriGlue_circle, toriValue]

variable (g m) in
/-- Shifting the coordinates of tuples of elements of the holed group indexed by integers. -/
def tupleShift : Multiplicative ℤ →* MulAut (ℤ → holedGroup g m) where
  toFun t :=
    { toFun := fun f i => f (i - t.toAdd)
      invFun := fun f i => f (i + t.toAdd)
      left_inv := fun f => funext fun i => by simp
      right_inv := fun f => funext fun i => by simp
      map_mul' := fun _ _ => rfl }
  map_one' := MulEquiv.ext fun f => funext fun i => by simp
  map_mul' s t := MulEquiv.ext fun f => funext fun i => by
    simp only [MulAut.mul_apply, MulEquiv.coe_mk, Equiv.coe_fn_mk, toAdd_mul]
    congr 1
    ring

/-- Tuples of elements of the holed group with the shifts. -/
abbrev ShiftGroup (g m : ℕ) : Type := (ℤ → holedGroup g m) ⋊[tupleShift g m] Multiplicative ℤ

/-- The shift, evaluated. -/
@[simp]
theorem tupleShift_apply (t : Multiplicative ℤ) (f : ℤ → holedGroup g m) (i : ℤ) :
    tupleShift g m t f i = f (i - t.toAdd) := rfl

/-- Gluing tori is injective. -/
theorem injective_toriGlue : Function.Injective (toriGlue g m) := by
  classical
  let δ : holedGroup g m → ShiftGroup g m := fun y => SemidirectProduct.inl (Pi.mulSingle 0 y)
  let t : ShiftGroup g m := SemidirectProduct.inr (Multiplicative.ofAdd 1)
  let Ψ : FreeGroup (Fin (g + m) ⊕ Fin (g + m)) →* ShiftGroup g m :=
    FreeGroup.lift (Sum.elim
    (Fin.addCases (fun i => δ (FreeGroup.of (Sum.inl (Sum.inl i)))) fun _ => t)
    (Fin.addCases (fun i => δ (FreeGroup.of (Sum.inl (Sum.inr i))))
      fun j => δ (FreeGroup.of (Sum.inr j))⁻¹))
  suffices key : ∀ y, (Ψ (toriGlue g m y)).right = 1 ∧ (Ψ (toriGlue g m y)).left 0 = y by
    intro x y h
    rw [← (key x).2, h, (key y).2]
  have hA : ∀ j : Fin m, Ψ (genA (Fin.natAdd g j)) = t := fun j => by
    refine FreeGroup.lift_apply_of.trans ?_
    rw [Sum.elim_inl, Fin.addCases_right]
  have hB : ∀ j : Fin m, Ψ (genB (Fin.natAdd g j)) = δ (FreeGroup.of (Sum.inr j))⁻¹ := fun j => by
    refine FreeGroup.lift_apply_of.trans ?_
    rw [Sum.elim_inr, Fin.addCases_right]
  intro y
  induction y using FreeGroup.induction_on with
  | C1 => simp
  | of x =>
    rcases x with (i | i) | j
    · simp [toriGlue, keptHandle, Ψ, δ]
    · simp [toriGlue, keptHandle, Ψ, δ]
    · rw [← circle_castSucc, toriGlue_circle]
      simp only [toriValue, Fin.lastCases_castSucc, torusLoop, commutatorElement_def, map_mul,
        map_inv, hA, hB]
      simp [δ, t]
  | inv_of x ih =>
    rw [map_inv, map_inv, SemidirectProduct.inv_left, SemidirectProduct.inv_right, ih.1]
    simp [ih.2]
  | mul x y hx hy =>
    rw [map_mul, map_mul]
    rw [SemidirectProduct.mul_left, SemidirectProduct.mul_right, hx.1, hy.1]
    simp [hx.2, hy.2]

/-- The endomorphism of the surface with tori glued of a framed automorphism. -/
def toriEnd (s : framedAut g m) :
    FreeGroup (Fin (g + m) ⊕ Fin (g + m)) →* FreeGroup (Fin (g + m) ⊕ Fin (g + m)) :=
  FreeGroup.lift (Sum.elim
    (Fin.addCases (fun i => toriGlue g m (s.1.right (FreeGroup.of (Sum.inl (Sum.inl i)))))
      fun j => (toriGlue g m (s.1.left j.castSucc))⁻¹ * genA (Fin.natAdd g j) *
        toriGlue g m (s.1.left j.castSucc))
    (Fin.addCases (fun i => toriGlue g m (s.1.right (FreeGroup.of (Sum.inl (Sum.inr i)))))
      fun j => (toriGlue g m (s.1.left j.castSucc))⁻¹ * genB (Fin.natAdd g j) *
        toriGlue g m (s.1.left j.castSucc)))

/-- It extends the automorphism. -/
theorem toriEnd_toriGlue (s : framedAut g m) (y : holedGroup g m) :
    toriEnd s (toriGlue g m y) = toriGlue g m (s.1.right y) := by
  refine DFunLike.congr_fun (f := (toriEnd s).comp (toriGlue g m))
    (g := (toriGlue g m).comp s.1.right.toMonoidHom) (FreeGroup.ext_hom _ _ ?_) y
  rintro ((i | i) | j)
  · simp [toriGlue, keptHandle, toriEnd]
  · simp [toriGlue, keptHandle, toriEnd]
  · rw [MonoidHom.comp_apply, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, ← circle_castSucc,
      s.2, map_mul, map_mul, map_inv, toriGlue_circle]
    simp [toriValue, torusLoop, commutatorElement_def, toriEnd, mul_assoc]

/-- It is multiplicative. -/
theorem toriEnd_mul (s t : framedAut g m) : toriEnd (s * t) = (toriEnd s).comp (toriEnd t) := by
  refine FreeGroup.ext_hom _ _ ?_
  have e' : ∀ y, (s * t).1.right y = s.1.right (t.1.right y) := fun y => rfl
  rintro (x | x) <;> induction x using Fin.addCases with
  | left i =>
    simp only [MonoidHom.comp_apply, toriEnd, FreeGroup.lift_apply_of, Sum.elim_inl, Sum.elim_inr,
      Fin.addCases_left, e']
    exact (toriEnd_toriGlue s _).symm
  | right j =>
    have h : ∀ y, toriEnd s (toriGlue g m y) = toriGlue g m (s.1.right y) := toriEnd_toriGlue s
    have hj : toriEnd s (genA (Fin.natAdd g j)) = (toriGlue g m (s.1.left j.castSucc))⁻¹ *
        genA (Fin.natAdd g j) * toriGlue g m (s.1.left j.castSucc) := by simp [toriEnd]
    have hj' : toriEnd s (genB (Fin.natAdd g j)) = (toriGlue g m (s.1.left j.castSucc))⁻¹ *
        genB (Fin.natAdd g j) * toriGlue g m (s.1.left j.castSucc) := by simp [toriEnd]
    rw [MonoidHom.comp_apply]
    conv_rhs => simp only [toriEnd, FreeGroup.lift_apply_of, Sum.elim_inl, Sum.elim_inr,
      Fin.addCases_right]
    simp only [← toriEnd.eq_def, map_mul, map_inv, h, hj, hj']
    simp [toriEnd, mul_assoc]

/-- The identity gives the identity. -/
theorem toriEnd_one : toriEnd (1 : framedAut g m) = MonoidHom.id _ := by
  refine FreeGroup.ext_hom _ _ ?_
  rintro (x | x) <;> induction x using Fin.addCases with
  | left i => simp [toriEnd, toriGlue, keptHandle]
  | right j => simp [toriEnd]

/-- The automorphism of the surface with tori glued. -/
def toriAut (s : framedAut g m) : MulAut (FreeGroup (Fin (g + m) ⊕ Fin (g + m))) :=
  (toriEnd s).toMulEquiv (toriEnd s⁻¹)
    (by rw [← toriEnd_mul, inv_mul_cancel, toriEnd_one])
    (by rw [← toriEnd_mul, mul_inv_cancel, toriEnd_one])

/-- The value of the automorphism. -/
@[simp]
theorem toriAut_apply (s : framedAut g m) (y : FreeGroup (Fin (g + m) ⊕ Fin (g + m))) :
    toriAut s y = toriEnd s y := rfl

/-- An element commuting with both generators of a torus is trivial. -/
theorem eq_one_of_commute_gens {u : FreeGroup (Fin (g + m) ⊕ Fin (g + m))} (j : Fin m)
    (ha : Commute u (genA (Fin.natAdd g j))) (hb : Commute u (genB (Fin.natAdd g j))) : u = 1 :=
  FreeGroup.eq_one_of_commute_of (by simp) ha hb

/-- The powers of the twist about a hole. -/
theorem holeTwist_zpow (k : Fin (p + 1)) (n : ℤ) :
    (holeTwist g p k : FramedPair g p) ^ n = ⟨Pi.mulSingle k (circle g p k ^ n), 1⟩ := by
  rw [show (holeTwist g p k : FramedPair g p) = SemidirectProduct.inl
      (Pi.mulSingle k (circle g p k)) from rfl, ← map_zpow, Pi.mulSingle_zpow]
  rfl

/-- **The kernel of filling the last hole, with trivial loop, is generated by its twist.** -/
theorem exists_eq_holeTwist_zpow (hT : TwistKernel (g + (p + 1)))
    {s : framedAut g (p + 1)} (hs : framedMap g (skipMap p (Fin.last (p + 1))) s = 1)
    (hloop : holedMap g (skipMap p (Fin.last (p + 1))) (s.1.left (Fin.last (p + 1))) = 1) :
    ∃ n : ℤ, (QuotientGroup.mk s : discGroup g (p + 1)) =
      QuotientGroup.mk (holeTwist g (p + 1) (Fin.last (p + 1))) ^ n := by
  set last := Fin.last (p + 1)
  set kill := holedMap g (skipMap p last)
  set t := innerPair g (p + 1) (s.1.left last) * s with ht
  have hmk : (QuotientGroup.mk t : discGroup g (p + 1)) = QuotientGroup.mk s := by
    rw [ht, QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff _).2
      (MonoidHom.mem_range.2 ⟨_, rfl⟩), one_mul]
  have htl : t.1.left last = 1 := by simp [ht]
  have htm : framedMap g (skipMap p last) t = 1 := by
    rw [ht, map_mul, framedMap_innerPair, hloop, map_one, one_mul, hs]
  clear_value t
  have hright : ∀ y, kill (t.1.right y) = kill y := fun y => by
    rw [← transportEnd_holedMap, ← framedMap_right, htm]; rfl
  have hleft : ∀ i : Fin (p + 1), kill (t.1.left i.castSucc) = 1 := fun i => by
    have := congrArg (fun u : framedAut g p => u.1.left i) htm
    simp only [framedMap_left] at this
    rwa [show skipMap p last i = i.castSucc from Fin.succAbove_last_apply i] at this
  set R := surfaceRelator (g + (p + 1))
  set N := Subgroup.normalClosure {R}
  let q : FreeGroup (Fin (g + (p + 1)) ⊕ Fin (g + (p + 1))) →* _ := QuotientGroup.mk' N
  have hq : ∀ y, kill y = 1 → q (toriGlue g (p + 1) y) = 1 := by
    let σ := holedMap g (doubleMap p (Fin.last p))
    have e : ((q.comp (toriGlue g (p + 1))).comp σ).comp kill = q.comp (toriGlue g (p + 1)) := by
      refine holedGroup_hom_ext (fun x => by simp [σ, kill]) fun j => ?_
      simp only [MonoidHom.comp_apply]
      have hR : q (toriGlue g (p + 1) (circle g (p + 1) last)) = 1 := by
        rw [toriGlue_circle_last, map_inv, inv_eq_one, QuotientGroup.mk'_apply,
          QuotientGroup.eq_one_iff]
        exact Subgroup.subset_normalClosure rfl
      rw [show σ (kill (circle g (p + 1) j)) = holedMap g (doubleMap p (Fin.last p))
          (holedMap g (skipMap p last) (circle g (p + 1) j)) from rfl, holedMap_holedMap,
        holedMap_circle, map_fibreProd, map_fibreProd]
      induction j using Fin.lastCases with
      | last =>
        rw [hR]
        refine List.prod_eq_one fun z hz => ?_
        obtain ⟨i, hi, -⟩ := List.mem_map.1 hz
        rw [mem_fibre] at hi
        exact absurd hi (by
          simp only [OrderHom.comp_coe, Function.comp_apply, Fin.ext_iff, skipMap_val,
            doubleMap_val, Fin.val_last, last]
          split_ifs <;> omega)
      | cast j =>
        by_cases hj : j = Fin.last p
        · subst hj
          have hf : fibre ((skipMap p last).comp (doubleMap p (Fin.last p)))
              (Fin.last p).castSucc = [(Fin.last p).castSucc, last] :=
            (pairwise_fibre _ _).eq_of_mem_iff
              (List.pairwise_pair.2 (Fin.castSucc_lt_last _)) fun x => by
              simp only [mem_fibre, List.mem_cons, List.not_mem_nil, or_false,
                OrderHom.comp_coe, Function.comp_apply, Fin.ext_iff, skipMap_val, doubleMap_val,
                Fin.val_castSucc, Fin.val_last, last]
              have := x.isLt
              split_ifs <;> omega
          rw [fibreProd, hf]
          simp [hR]
        · have hf : fibre ((skipMap p last).comp (doubleMap p (Fin.last p))) j.castSucc =
              [j.castSucc] :=
            (pairwise_fibre _ _).eq_of_mem_iff (List.pairwise_singleton _ _) fun x => by
              simp only [mem_fibre, List.mem_cons, List.not_mem_nil, or_false,
                OrderHom.comp_coe, Function.comp_apply, Fin.ext_iff, skipMap_val, doubleMap_val,
                Fin.val_castSucc, Fin.val_last, last]
              have := x.isLt
              have := Fin.val_ne_iff.2 hj
              simp only [Fin.val_last] at this
              split_ifs <;> omega
          rw [fibreProd, hf]
          simp
    intro y hy
    have := DFunLike.congr_fun e y
    simp only [MonoidHom.comp_apply, hy, map_one] at this
    exact this.symm
  have hdiff : ∀ a b, kill a = kill b →
      q (toriGlue g (p + 1) a) = q (toriGlue g (p + 1) b) := fun a b hab => by
    have := hq (a * b⁻¹) (by rw [map_mul, map_inv, hab, mul_inv_cancel])
    rwa [map_mul, map_inv, map_mul, map_inv, mul_inv_eq_one] at this
  have hstab : toriAut t ∈ wordStabilizer (g + (p + 1)) := by
    rw [MulAction.mem_stabilizer_iff, MulAut.smul_def, toriAut_apply]
    have := toriEnd_toriGlue t (circle g (p + 1) last)
    rw [t.2, htl, inv_one, one_mul, mul_one, toriGlue_circle_last, map_inv, inv_inj] at this
    exact this
  have hmod : ∀ x, q (toriEnd t x) = q x := by
    intro x
    refine DFunLike.congr_fun (f := q.comp (toriEnd t)) (g := q) (FreeGroup.ext_hom _ _ ?_) x
    have hw : ∀ i, q (toriGlue g (p + 1) (t.1.left i)) = 1 := by
      intro i
      induction i using Fin.lastCases with
      | last => rw [htl, map_one, map_one]
      | cast i => exact hq _ (hleft i)
    rintro (x | x) <;> induction x using Fin.addCases with
    | left i =>
      simp only [MonoidHom.comp_apply, toriEnd, FreeGroup.lift_apply_of, Sum.elim_inl,
        Sum.elim_inr, Fin.addCases_left]
      rw [hdiff _ _ (hright _)]
      simp [toriGlue, keptHandle]
    | right j => simp [toriEnd, map_mul, map_inv, hw]
  obtain ⟨n, hn⟩ := hT _ hstab fun x => by
    have := hmod x
    rwa [toriAut_apply, ← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_inv,
      mul_inv_eq_one]
  set c := circle g (p + 1) last
  have hconj : ∀ x, toriEnd t x = R ^ n * x * (R ^ n)⁻¹ := fun x => by
    rw [← toriAut_apply, hn, MulAut.conj_apply]
  have hRc : R ^ n = toriGlue g (p + 1) (c ^ (-n)) := by
    rw [map_zpow, toriGlue_circle_last, inv_zpow', neg_neg]
  have hphi : ∀ y, t.1.right y = c ^ (-n) * y * (c ^ (-n))⁻¹ := fun y => injective_toriGlue <| by
    rw [← toriEnd_toriGlue, hconj, hRc]; simp
  have hwn : ∀ j : Fin (p + 1), t.1.left j.castSucc = c ^ n := by
    intro j
    set u := toriGlue g (p + 1) (t.1.left j.castSucc) * R ^ n with hu
    have hu1 : ∀ x, toriEnd t x = (toriGlue g (p + 1) (t.1.left j.castSucc))⁻¹ * x *
        toriGlue g (p + 1) (t.1.left j.castSucc) → Commute u x := fun x hx => by
      rw [hconj] at hx
      have h2 : toriGlue g (p + 1) (t.1.left j.castSucc) * (R ^ n * x * (R ^ n)⁻¹) =
          x * toriGlue g (p + 1) (t.1.left j.castSucc) := by rw [hx]; simp [mul_assoc]
      calc u * x = toriGlue g (p + 1) (t.1.left j.castSucc) * (R ^ n * x * (R ^ n)⁻¹) * R ^ n := by
            simp [hu, mul_assoc]
        _ = x * u := by rw [h2, hu, mul_assoc]
    have h1 : u = 1 := eq_one_of_commute_gens j (hu1 _ (by simp [toriEnd]))
      (hu1 _ (by simp [toriEnd]))
    refine injective_toriGlue ?_
    rw [hu, mul_eq_one_iff_eq_inv] at h1
    rw [h1, hRc, ← map_inv, zpow_neg, inv_inv]
  refine ⟨-n, hmk.symm.trans ?_⟩
  have hz : (holeTwist g (p + 1) last ^ (-n)).1 = _ :=
    (SubgroupClass.coe_zpow _ _).trans (holeTwist_zpow last (-n))
  have e : t = innerPair g (p + 1) (c ^ (-n)) * holeTwist g (p + 1) last ^ (-n) := by
    refine framedAut_ext (fun i => ?_) fun x => ?_
    · rw [Subgroup.coe_mul, SemidirectProduct.mul_left, Pi.mul_apply, tupleAut_apply,
        innerPair_left, hz, innerPair_right]
      induction i using Fin.lastCases with
      | last => simp [htl, c, last]
      | cast i => simp [hwn, last]
    · rw [hphi, Subgroup.coe_mul, SemidirectProduct.mul_right, MulAut.mul_apply, innerPair_right,
        hz]
      rfl
  rw [e, QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff _).2
    (MonoidHom.mem_range.2 ⟨_, rfl⟩), one_mul, QuotientGroup.mk_zpow]

end StableMappingClass.Closing
