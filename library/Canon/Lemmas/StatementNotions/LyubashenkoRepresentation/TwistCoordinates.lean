import Canon.Lemmas.Surface.TwistTransvection.Crossing
import Canon.Lemmas.Surface.TwistTransvection.Twist
import Canon.Surface.HandleCurves

/-!
# Dehn twists on the classes of maps to the circle modulo two

The mapping class group of a closed surface acts on the classes of maps to the circle modulo two.
In the coordinates given by the degrees along the meridians and the longitudes of the handles, a
twist about a curve is the transvection at the vector of its crossings with them.

## Main definitions

* `StatementNotions.modTwoAction`: the action.
* `StatementNotions.transvection`: the transvections of the standard symplectic form.
* `StatementNotions.CrossParity`: the crossings of two curves modulo two.

## Main results

* `StatementNotions.exists_twistCoordinates`: coordinates in which twists are transvections.
* `StatementNotions.exists_handleCoordinates`: the twists about the curves of the handles.
-/

open Set Function Surface Bruschlinsky
open scoped Manifold ContDiff

noncomputable section

namespace StatementNotions

section Transvection

variable {n : ℕ}

/-- The transvection at the vector `κ` for the standard symplectic form modulo two. -/
def transvection (κ v : Fin n → ZMod 2 × ZMod 2) : Fin n → ZMod 2 × ZMod 2 :=
  v + (∑ i, ((v i).2 * (κ i).1 + (v i).1 * (κ i).2)) • κ

/-- The transvection at a second basis vector. -/
theorem transvection_snd (k : Fin n) (v : Fin n → ZMod 2 × ZMod 2) :
    transvection (fun i => (0, if i = k then 1 else 0)) v =
      update v k ((v k).1, (v k).2 + (v k).1) := by
  funext i
  rcases eq_or_ne i k with rfl | h
  · ext <;> simp [transvection]
  · ext <;> simp [transvection, h]

/-- The transvection at a first basis vector. -/
theorem transvection_fst (k : Fin n) (v : Fin n → ZMod 2 × ZMod 2) :
    transvection (fun i => (if i = k then 1 else 0, 0)) v =
      update v k ((v k).1 + (v k).2, (v k).2) := by
  funext i
  rcases eq_or_ne i k with rfl | h
  · ext <;> simp [transvection]
  · ext <;> simp [transvection, h]

/-- The transvection at the sum of two second basis vectors. -/
theorem transvection_pair {k l : Fin n} (hkl : k ≠ l) (v : Fin n → ZMod 2 × ZMod 2) :
    transvection (fun i => (0, if i = k ∨ i = l then 1 else 0)) v =
      update (update v k ((v k).1, (v k).2 + ((v k).1 + (v l).1))) l
        ((v l).1, (v l).2 + ((v k).1 + (v l).1)) := by
  have h1 : ∀ i, (v i).1 * (if i = k ∨ i = l then 1 else 0) =
      (if i = k then (v i).1 else 0) + if i = l then (v i).1 else 0 := fun i => by
    by_cases h : i = k
    · simp [h, hkl]
    · simp [h]
  funext i
  simp only [transvection, mul_zero, zero_add, h1, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]
  rcases eq_or_ne i l with rfl | h
  · ext <;> simp
  · rcases eq_or_ne i k with rfl | h'
    · ext <;> simp [h]
    · ext <;> simp [h, h']

end Transvection

section Topology

variable {S : Type*} [TopologicalSpace S]

/-- The number `t` modulo two of crossings of two curves that cross once, are disjoint or equal. -/
def CrossParity (c c' : Set S) (t : ZMod 2) : Prop :=
  t = 1 ∧ CrossOnce c c' ∨ t = 0 ∧ (Disjoint c c' ∨ c = c')

/-- The parity of the crossings is symmetric. -/
theorem CrossParity.symm {c c' : Set S} {t : ZMod 2} (h : CrossParity c c' t) :
    CrossParity c' c t :=
  h.imp (And.imp_right CrossOnce.symm) (And.imp_right (Or.imp (fun h => h.symm) Eq.symm))

/-- The pull back along the identity is the identity. -/
theorem pullbackModTwo_id (v : ModN (H1 S) 2) : pullbackModTwo (ContinuousMap.id S) v = v := by
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ v
  change ModN.mkQ 2 (pullback _ a) = ModN.mkQ 2 a
  rw [pullback_id]

/-- The pull back along a composite. -/
theorem pullbackModTwo_comp (f g : C(S, S)) (v : ModN (H1 S) 2) :
    pullbackModTwo (g.comp f) v = pullbackModTwo f (pullbackModTwo g v) := by
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ v
  change ModN.mkQ 2 (pullback _ a) = ModN.mkQ 2 (pullback _ (pullback _ a))
  rw [pullback_comp]

end Topology

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] {o : Manifold.Orientation (𝓡 2) S}

/-- The action of the mapping class group on the classes of maps to the circle modulo two. -/
def modTwoAction (o : Manifold.Orientation (𝓡 2) S) :
    Mod o (∅ : Set S) →* Equiv.Perm (ModN (H1 S) 2) :=
  QuotientGroup.lift _
    { toFun := fun f =>
        { toFun := pullbackModTwo ((f : S ≃ₜ S).symm : C(S, S))
          invFun := pullbackModTwo ((f : S ≃ₜ S) : C(S, S))
          left_inv := fun v => by
            rw [← pullbackModTwo_comp, Homeomorph.symm_comp_toContinuousMap, pullbackModTwo_id]
          right_inv := fun v => by
            rw [← pullbackModTwo_comp, Homeomorph.toContinuousMap_comp_symm, pullbackModTwo_id] }
      map_one' := Equiv.ext fun v => pullbackModTwo_id v
      map_mul' := fun f g => Equiv.ext fun v =>
        pullbackModTwo_comp ((f : S ≃ₜ S).symm : C(S, S)) ((g : S ≃ₜ S).symm : C(S, S)) v }
    fun f hf => Equiv.ext fun v => by
      change pullbackModTwo (((f⁻¹ : diffeoGroup o (∅ : Set S)) : S ≃ₜ S) : C(S, S)) v = v
      rw [pullbackModTwo_eq_of_mk_eq (g := 1) ((QuotientGroup.eq_one_iff _).2 (inv_mem hf))]
      exact pullbackModTwo_id v

/-- The inverse of the class of a diffeomorphism acts by the pull back. -/
theorem modTwoAction_inv (f : diffeoGroup o (∅ : Set S)) (v : ModN (H1 S) 2) :
    modTwoAction o (QuotientGroup.mk f)⁻¹ v = pullbackModTwo ((f : S ≃ₜ S) : C(S, S)) v := by
  rw [map_inv]
  rfl

variable [T2Space S]

/-- **The action of a twist** on the classes of maps to the circle modulo two: it adds to a class
its degree along the curve times a class whose degree along a curve is the parity of the
crossings. -/
theorem exists_dualClass {c : Set S} {s : Mod o (∅ : Set S)} (h : IsDehnTwist o ∅ c s) :
    ∃ (γ : C(Circle, S)) (D : ModN (H1 S) 2), Injective γ ∧ range γ = c ∧
      (∀ γ' : C(Circle, S), Injective γ' → ∀ t, CrossParity (range γ') c t →
        degreeModTwo γ' D = t) ∧ ∀ v, modTwoAction o s⁻¹ v = v + degreeModTwo γ v • D := by
  obtain ⟨e, d, rfl, he, hsm, hbij, hd, hdo, hact⟩ := h.exists_pullbackModTwo_eq
  obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective s
  refine ⟨core e, ModN.mkQ 2 (cls d), fun x y hxy => congrArg Prod.fst (he.injective hxy), rfl,
    fun γ' hγ' t h => ?_, fun v => (modTwoAction_inv f v).trans (hact f rfl v)⟩
  change (Circle.degree (d.comp γ') : ZMod 2) = t
  rcases h with ⟨rfl, h⟩ | ⟨rfl, h | h⟩
  · exact ZMod.intCast_eq_one_iff_odd.2 (odd_degree_dualMap he hsm hbij hd hdo γ' hγ' h)
  · rw [degree_dualMap_eq_zero hd hdo γ' h.symm, Int.cast_zero]
  · have : d.comp γ' = ContinuousMap.const Circle (-1) := ContinuousMap.ext fun z =>
      (dualMap_eq_neg_one_iff hd hdo).2 (h ▸ mem_range_self z)
    rw [this, Circle.degree_const, Int.cast_zero]

/-- **Coordinates for twists.** The degrees modulo two along curves `d j` and `b j`, each `d j`
crossing `b j` once and no others, are coordinates for the classes of maps to the circle modulo two.
A twist about a curve acts by the transvection at the vector of its crossings. -/
theorem exists_twistCoordinates {n : ℕ} {d b : Fin n → Set S}
    (hS : IsOfType S n 0 0) (hd : ∀ j, ∃ s, IsDehnTwist o ∅ (d j) s)
    (hb : ∀ j, ∃ s, IsDehnTwist o ∅ (b j) s) (hdd : ∀ i j, CrossParity (d i) (d j) 0)
    (hbb : ∀ i j, CrossParity (b i) (b j) 0)
    (hdb : ∀ i j, CrossParity (d i) (b j) (if i = j then 1 else 0)) :
    ∃ ν : ModN (H1 S) 2 ≃ (Fin n → ZMod 2 × ZMod 2), ∀ (c : Set S) (κ : Fin n → ZMod 2 × ZMod 2),
      (∀ i, CrossParity c (d i) (κ i).1 ∧ CrossParity c (b i) (κ i).2) →
      ∀ s, IsDehnTwist o ∅ c s → ∀ v, ν (modTwoAction o s⁻¹ v) = transvection κ (ν v) := by
  choose sd hsd using hd
  choose sb hsb using hb
  choose γ D hγ hγd hD _ using fun j => exists_dualClass (hsd j)
  choose δ B hδ hδb hB _ using fun j => exists_dualClass (hsb j)
  let N : ModN (H1 S) 2 →ₗ[ZMod 2] (Fin n → ZMod 2 × ZMod 2) :=
    LinearMap.pi fun i => (degreeModTwo (γ i)).prod (degreeModTwo (δ i))
  have hND : ∀ i j, N (D j) i = (0, if i = j then 1 else 0) := fun i j => Prod.ext
    (hD j _ (hγ i) _ (hγd i ▸ hdd i j))
    (hD j _ (hδ i) _ (hδb i ▸ by simpa only [eq_comm] using (hdb j i).symm))
  have hNB : ∀ i j, N (B j) i = (if i = j then 1 else 0, 0) := fun i j => Prod.ext
    (hB j _ (hγ i) _ (hγd i ▸ hdb i j)) (hB j _ (hδ i) _ (hδb i ▸ hbb i j))
  have hsum : ∀ x : Fin n → ZMod 2 × ZMod 2, N (∑ j, ((x j).2 • D j + (x j).1 • B j)) = x := by
    intro x
    funext i
    simp only [map_sum, map_add, map_smul, Finset.sum_apply, Pi.add_apply, Pi.smul_apply, hND, hNB]
    ext <;> simp [Prod.fst_sum, Prod.snd_sum]
  obtain ⟨-, -, -, hfin, hrank, -⟩ := hS.exists_parityForm
  have hbij : Bijective N := by
    have hs : Surjective N := fun x => ⟨_, hsum x⟩
    refine ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).2 hs, hs⟩
    rw [hrank, Module.finrank_pi_fintype]
    simp [mul_comm]
  refine ⟨Equiv.ofBijective N hbij, fun c κ hκ s hs v => ?_⟩
  obtain ⟨ε, C, hε, rfl, hC, hact⟩ := exists_dualClass hs
  have hv : v = ∑ j, ((N v j).2 • D j + (N v j).1 • B j) := hbij.1 (hsum (N v)).symm
  have h1 : degreeModTwo ε v = ∑ i, ((N v i).2 * (κ i).1 + (N v i).1 * (κ i).2) := by
    conv_lhs => rw [hv]
    simp only [map_sum, map_add, map_smul, smul_eq_mul, hD _ _ hε _ (hκ _).1, hB _ _ hε _ (hκ _).2]
  have h2 : N C = κ := funext fun i => Prod.ext (hC _ (hγ i) _ (hγd i ▸ (hκ i).1.symm))
    (hC _ (hδ i) _ (hδb i ▸ (hκ i).2.symm))
  change N _ = transvection κ (N v)
  rw [hact, map_add, map_smul, h1, h2]
  rfl

/-- **The twists about the curves of the handles** in coordinates, the handle `j` in position `j`
from the right. -/
theorem exists_handleCoordinates {n : ℕ} {d b e : Fin (n + 1) → Set S} {c : Fin n → Set S}
    (h : IsHandleCurves d b c e) (hd : ∀ j, ∃ s, IsDehnTwist o ∅ (d j) s)
    (hb : ∀ j, ∃ s, IsDehnTwist o ∅ (b j) s) :
    ∃ ν : ModN (H1 S) 2 ≃ (Fin (n + 1) → ZMod 2 × ZMod 2),
      (∀ j s, IsDehnTwist o ∅ (d j) s ∨ IsDehnTwist o ∅ (e j) s → ∀ v,
        ν (modTwoAction o s⁻¹ v) =
          update (ν v) j.rev ((ν v j.rev).1, (ν v j.rev).2 + (ν v j.rev).1)) ∧
      (∀ j s, IsDehnTwist o ∅ (b j) s → ∀ v, ν (modTwoAction o s⁻¹ v) =
        update (ν v) j.rev ((ν v j.rev).1 + (ν v j.rev).2, (ν v j.rev).2)) ∧
      ∀ (j : Fin n) s, IsDehnTwist o ∅ (c j) s → ∀ v, ν (modTwoAction o s⁻¹ v) =
        let x := ν v j.rev.castSucc
        let y := ν v j.rev.succ
        update (update (ν v) j.rev.castSucc (x.1, x.2 + (x.1 + y.1))) j.rev.succ
          (y.1, y.2 + (x.1 + y.1)) := by
  have hdd : ∀ i j, CrossParity (d i) (d j) 0 := fun i j => .inr ⟨rfl, by
    rcases eq_or_ne i j with rfl | hij
    exacts [.inr rfl, .inl (h.disjoint_handles i j hij).1]⟩
  have hbb : ∀ i j, CrossParity (b i) (b j) 0 := fun i j => .inr ⟨rfl, by
    rcases eq_or_ne i j with rfl | hij
    exacts [.inr rfl, .inl (h.disjoint_handles i j hij).2.2.1]⟩
  have hdb : ∀ i j, CrossParity (d i) (b j) (if i = j then 1 else 0) := fun i j => by
    rcases eq_or_ne i j with rfl | hij
    · exact .inl ⟨if_pos rfl, h.crossOnce_ab i⟩
    · exact .inr ⟨if_neg hij, .inl (h.disjoint_handles i j hij).2.1⟩
  have hed : ∀ i j, CrossParity (e i) (d j) 0 := fun i j => .inr ⟨rfl, by
    rcases eq_or_ne i j with rfl | hij
    · rcases eq_or_ne i 0 with rfl | hi
      exacts [.inr h.e_zero, .inl (h.disjoint_ae i hi).symm]
    · exact .inl (h.disjoint_handles i j hij).2.2.2.1⟩
  have heb : ∀ i j, CrossParity (e i) (b j) (if i = j then 1 else 0) := fun i j => by
    rcases eq_or_ne i j with rfl | hij
    · exact .inl ⟨if_pos rfl, h.crossOnce_eb i⟩
    · exact .inr ⟨if_neg hij, .inl (h.disjoint_handles i j hij).2.2.2.2.1⟩
  obtain ⟨ν, hν⟩ := exists_twistCoordinates (o := o) (d := d ∘ Fin.rev) (b := b ∘ Fin.rev)
    h.isOfType (fun _ => hd _) (fun _ => hb _) (fun _ _ => hdd _ _) (fun _ _ => hbb _ _)
    fun i j => by simpa using hdb i.rev j.rev
  have hr : ∀ i j : Fin (n + 1), (i = j.rev) = (j = i.rev) := fun i j =>
    propext (Fin.rev_eq_iff.symm.trans eq_comm)
  refine ⟨ν, fun j s hs v => ?_, fun j s hs v => ?_, fun j s hs v => ?_⟩
  · rw [← transvection_snd]
    simp only [hr _ j]
    rcases hs with hs | hs
    · exact hν _ _ (fun i => ⟨hdd _ _, hdb j i.rev⟩) s hs v
    · exact hν _ _ (fun i => ⟨hed _ _, heb j i.rev⟩) s hs v
  · rw [← transvection_fst]
    simp only [hr _ j, eq_comm (a := j)]
    exact hν _ _ (fun i => ⟨(hdb i.rev j).symm, hbb _ _⟩) s hs v
  · refine (hν _ _ (fun i => ⟨.inr ⟨rfl, .inl ((h.disjoint_c j).1 _).1⟩, ?_⟩) s hs v).trans
      (transvection_pair (Fin.castSucc_lt_succ).ne (ν v))
    change CrossParity (c j) (b i.rev) (if _ then 1 else 0)
    split_ifs with hi
    · refine .inl ⟨rfl, ?_⟩
      rcases hi with rfl | rfl
      · rw [Fin.rev_castSucc, Fin.rev_rev]
        exact (h.crossOnce_cb j).2
      · rw [Fin.rev_succ, Fin.rev_rev]
        exact (h.crossOnce_cb j).1
    · rw [not_or, ← Fin.rev_succ, ← Fin.rev_castSucc, hr, hr _ j.castSucc] at hi
      exact .inr ⟨rfl, .inl ((h.disjoint_c j).2 _ (Ne.symm hi.2) (Ne.symm hi.1))⟩

end StatementNotions

end
