/-
The Lie algebra weight system of a closure of strands as a trace of the weight of the strands.
-/
import Canon.ChordDiagram.LieWeightSystem
import Canon.Lemmas.ChordDiagram.Code
import Canon.Lemmas.StrandChord.Closures
import Canon.Lemmas.StrandChord.LieWeight.Basic
import Canon.Lemmas.StrandChord.TurnLine
import Mathlib.LinearAlgebra.PiTensorProduct.Basic

/-!
# Weight systems of closures

An orthonormal basis of a Lie algebra with an invariant form gives, in every algebra with a Lie
map from the Lie algebra, an invariant family (`Raw.isInvariantFamily_orthonormal`), hence a
weight of chord diagrams on strands.  A functional on chord diagrams that gives codes the state
sums with a linear functional on every circle, such as `ChordDiagram.lieWeightSystem` with the
trace (`ChordAlgebra.lieWeightSystem_of_code`), gives the closure of the strands along circles the
weight of the strands followed by the product over the circles of the functionals of the products
along the circle (`ChordAlgebra.apply_closures_eq_lift`).
-/

open scoped TensorProduct

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

namespace StrandChord

open ChordDiagram

variable {R : Type*} [CommRing R]

section Family

variable {A : Type*} [Ring A] [Algebra R A] {L : Type*} [LieRing L] [LieAlgebra R L] {n : ℕ}

/-- A basis orthonormal for an invariant form gives an invariant family in every algebra to which
the Lie algebra maps. -/
theorem Raw.isInvariantFamily_orthonormal (B : LinearMap.BilinForm R L) (hB : B.lieInvariant L)
    (b : Module.Basis (Fin n) R L) (hb : ∀ i j, B (b i) (b j) = if i = j then 1 else 0)
    (ρ : L →ₗ⁅R⁆ A) : Raw.IsInvariantFamily R fun a => ρ (b a) := by
  have hrepr : ∀ y k, b.repr y k = B y (b k) := fun y k => by
    conv_rhs => rw [← b.sum_repr y]
    rw [map_sum, LinearMap.sum_apply]
    simp [hb]
  have hsum : ∀ y z, B y z = ∑ k, b.repr z k * b.repr y k := fun y z => by
    conv_lhs => rw [← b.sum_repr z]
    simp [map_sum, hrepr]
  have hsymm : ∀ y z, B y z = B z y := fun y z => by
    rw [hsum, hsum]
    simp [mul_comm]
  refine ⟨fun p q r => B ⁅b p, b q⁆ (b r), fun p q r => ?_, fun p q => ?_⟩
  · calc B ⁅b r, b q⁆ (b p) = -B ⁅b q, b r⁆ (b p) := by
          rw [← lie_skew (b r) (b q), map_neg, LinearMap.neg_apply]
      _ = B ⁅b q, b p⁆ (b r) := by rw [hB (b q) (b r) (b p), neg_neg, hsymm]
      _ = -B ⁅b p, b q⁆ (b r) := by rw [← lie_skew (b q) (b p), map_neg, LinearMap.neg_apply]
  · show ρ (b p) * ρ (b q) - ρ (b q) * ρ (b p) = _
    rw [← Ring.lie_def, ← LieHom.map_lie]
    conv_lhs => rw [← b.sum_repr ⁅b p, b q⁆]
    rw [← LieHom.coe_toLinearMap, map_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [map_smul, hrepr]

end Family

section Trace

variable {ι : Type*} [DecidableEq ι] {k : ℕ} {A : Type*} [Ring A] [Algebra R A] {V : Type*}
  [AddCommGroup V] [Module R V]

/-- The product over the circles of linear functionals of the products along the circles, as a
multilinear map on the labels of the strands, when the lists of the circles share the strands
among them. -/
theorem exists_closureFunctional (η : A →ₐ[R] Module.End R V)
    (T : Fin k → Module.End R V →ₗ[R] R) {comp : ι → Fin k}
    {o : Fin k → List ι} (ho : ∀ s i, s ∈ o i ↔ comp s = i) (hnd : ∀ i, (o i).Nodup) :
    ∃ φ : MultilinearMap R (fun _ : ι => A) R,
      ∀ m, φ m = ∏ c, T c ((o c).map fun s => η (m s)).prod := by
  have key : ∀ (m : ι → A) (i : ι), ∃ ℓ : A →ₗ[R] R, ∀ a, (∏ c,
      T c ((o c).map fun s => η (Function.update m i a s)).prod) = ℓ a := by
    intro m i
    obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem ((ho i (comp i)).mpr rfl)
    have hnd' := hnd (comp i)
    rw [hl, List.nodup_middle, List.nodup_cons, List.mem_append, not_or] at hnd'
    refine ⟨(∏ c ∈ Finset.univ.erase (comp i),
        T c ((o c).map fun s => η (m s)).prod) •
      (T (comp i) ∘ₗ LinearMap.mulLeft R (l₁.map fun s => η (m s)).prod ∘ₗ
        LinearMap.mulRight R (l₂.map fun s => η (m s)).prod ∘ₗ η.toLinearMap), fun a => ?_⟩
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (comp i)),
      Finset.prod_congr rfl fun c hc => by
        rw [List.map_congr_left fun s hs => by
          rw [Function.update_of_ne fun e : s = i => Finset.ne_of_mem_erase hc
            (((ho s c).mp hs).symm.trans (congrArg comp e))]], hl]
    have h₁ : (l₁.map fun s => η (Function.update m i a s)) = l₁.map fun s => η (m s) :=
      List.map_congr_left fun s hs => by
        rw [Function.update_of_ne fun e : s = i => hnd'.1.1 (e ▸ hs)]
    have h₂ : (l₂.map fun s => η (Function.update m i a s)) = l₂.map fun s => η (m s) :=
      List.map_congr_left fun s hs => by
        rw [Function.update_of_ne fun e : s = i => hnd'.1.2 (e ▸ hs)]
    simp [h₁, h₂, mul_comm]
  let dec : DecidableEq ι := inferInstance
  refine ⟨{ toFun := fun m => ∏ c, T c ((o c).map fun s => η (m s)).prod
            map_update_add' := fun {inst} m i a a' => ?_
            map_update_smul' := fun {inst} m i r a => ?_ }, fun m => rfl⟩
  · obtain rfl : inst = dec := Subsingleton.elim _ _
    obtain ⟨ℓ, hℓ⟩ := key m i
    exact (hℓ _).trans ((map_add ℓ a a').trans (congrArg₂ (· + ·) (hℓ a).symm (hℓ a').symm))
  · obtain rfl : inst = dec := Subsingleton.elim _ _
    obtain ⟨ℓ, hℓ⟩ := key m i
    exact (hℓ _).trans ((map_smul ℓ r a).trans (congrArg (r • ·) (hℓ a).symm))

namespace ChordAlgebra

variable {L : Type*} [LieRing L] [LieAlgebra R L] {n : ℕ}
  (B : LinearMap.BilinForm R L) (hB : B.lieInvariant L) (b : Module.Basis (Fin n) R L)
  (hb : ∀ i j, B (b i) (b j) = if i = j then 1 else 0) (ρ : L →ₗ⁅R⁆ Module.End R V)

omit [DecidableEq ι] in
/-- The value of the weight system on the class of a code is its state sum. -/
theorem lieWeightSystem_of_code {w : Fin k → List ℕ} (hw : IsCode w) :
    lieWeightSystem B hB b hb ρ k (Space.of R (OnCircles.mk w hw)) =
      ∑ σ : ↥(flat w).toFinset → Fin n, ∏ c, LinearMap.trace R V (stateOps b ρ w σ c).prod := by
  rw [lieWeightSystem, Space.of]
  erw [Submodule.liftQ_apply]
  rw [Finsupp.linearCombination_single, one_smul,
    OnCircles.lift_mk _ (fun w r _ => lieStateSum_rotate _ ρ w r)
      (fun w f _ hf => lieStateSum_map _ ρ w f hf) hw]
  exact lieStateSum_eq b ρ w rfl

omit B hB hb in
/-- A functional that gives codes the state sums with the functional `T c` on the circle `c` gives
the closure of a chord diagram on strands the weight of the strands followed by these functionals
along the circles. -/
theorem apply_closures_eq_lift {W : Space R k →ₗ[R] R} {T : Fin k → Module.End R V →ₗ[R] R}
    (hW : ∀ (w : Fin k → List ℕ) (hw : IsCode w), W (Space.of R (OnCircles.mk w hw)) =
      ∑ σ : ↥(flat w).toFinset → Fin n, ∏ c, T c (stateOps b ρ w σ c).prod)
    (η : A →ₐ[R] Module.End R V) {x : Fin n → A} (hx : Raw.IsInvariantFamily R x)
    (hρ : ∀ a, η (x a) = ρ (b a)) {comp : ι → Fin k} {o : Fin k → List ι}
    (ho : ∀ s i, s ∈ o i ↔ comp s = i) (hnd : ∀ i, (o i).Nodup)
    {φ : MultilinearMap R (fun _ : ι => A) R}
    (hφ : ∀ m, φ m = ∏ c, T c ((o c).map fun s => η (m s)).prod) (X : ChordAlgebra R ι) :
    W (closures R comp o X) = PiTensorProduct.lift φ (lieWeight R hx X) := by
  refine DFunLike.congr_fun (LinearMap.ext_on_range (span_range_of R)
    (f := W ∘ₗ closures R comp o)
    (g := PiTensorProduct.lift φ ∘ₗ (lieWeight R hx).toLinearMap) fun D => ?_) X
  show W (closures R comp o (of R ι D)) =
    PiTensorProduct.lift φ (lieWeight R hx (of R ι D))
  classical
  rw [closures_of R (fun s => (ho s _).mpr rfl), lieWeight_of]
  have hglue : D.glue (fun s => (s, 0)) (fun _ => false) = D := by
    unfold Diagram.glue
    rw [show Sym2.map (Diagram.gluePt (fun s : ι => (s, 0)) (fun _ => false) (2 * D.degree)) = id
      from by
        funext c
        induction c using Sym2.ind with
        | _ u v => simp [Diagram.gluePt], Finset.image_id, Diagram.ofRaw_chords]
  set N := D.chords.toList.map fun c => ({c} : Finset (Sym2 (ι × ℕ))) with hN
  set a : Finset (Sym2 (ι × ℕ)) → ℕ := N.idxOf with ha
  have hat : ∀ z ∈ chordPoints D.chords, ∃ c, ∃ _ : c ∈ D.chords, z ∈ c ∧
      chordsAt D.chords z = {c} := by
    intro z hz
    obtain ⟨c, hc, hzc⟩ := Raw.mem_points.mp hz
    refine ⟨c, hc, hzc, ?_⟩
    ext c'
    simp only [chordsAt, Finset.mem_filter, Finset.mem_singleton]
    exact ⟨fun h => (D.isValid_chords.eq_of_mem h.1 hc h.2 hzc), fun h => h ▸ ⟨hc, hzc⟩⟩
  have hainj : ∀ c ∈ D.chords, ∀ c' ∈ D.chords, a {c} = a {c'} → c = c' := by
    intro c hc c' _ h
    exact Finset.singleton_injective ((List.idxOf_inj
      (List.mem_map.mpr ⟨c, Finset.mem_toList.mpr hc, rfl⟩)).1 h)
  have ha' : ∀ z ∈ chordPoints D.chords, ∀ z' ∈ chordPoints D.chords,
      a (chordsAt D.chords z) = a (chordsAt D.chords z') →
        chordsAt D.chords z = chordsAt D.chords z' := by
    intro z hz z' hz' h
    obtain ⟨c, hc, -, e⟩ := hat z hz
    obtain ⟨c', hc', -, e'⟩ := hat z' hz'
    rw [e, e'] at h ⊢
    rw [hainj c hc c' hc' h]
  have hclass := Diagram.closuresClass_glue_turn R ho hnd (fun _ => false) D a ha'
  rw [hglue] at hclass
  set g : ι × ℕ → ℕ := fun z => a (chordsAt D.chords z) with hg
  set l : Fin k → List (ι × ℕ) := fun i =>
    (o i).flatMap fun s => (List.range (D.count s)).reverse.map fun h => (s, h) with hl
  have hw : (fun i => ((o i).flatMap fun s => if (false : Bool) then (D.strandLetters s).reverse
      else D.strandLetters s).map a) = fun i => (l i).map g := by
    funext i
    simp only [hl, Diagram.strandLetters, List.map_flatMap, List.map_map, Bool.false_eq_true,
      if_false]
    rfl
  rw [hclass, hw]
  have hmem : ∀ i z, z ∈ l i ↔ z ∈ chordPoints D.chords ∧ comp z.1 = i := by
    intro i z
    simp only [hl, List.mem_flatMap, List.mem_map, List.mem_reverse, List.mem_range]
    constructor
    · rintro ⟨s, hs, h, hh, rfl⟩
      exact ⟨(D.mem_points_iff s h).mpr hh, (ho s i).mp hs⟩
    · rintro ⟨hz, hzi⟩
      exact ⟨z.1, (ho z.1 i).mpr hzi, z.2, (D.mem_points_iff z.1 z.2).mp hz, rfl⟩
  have hlnd : ∀ i, (l i).Nodup := by
    intro i
    rw [hl, List.nodup_flatMap]
    refine ⟨fun s _ => (List.nodup_reverse.mpr List.nodup_range).map fun p q h =>
      (Prod.mk.inj h).2, (hnd i).imp fun {s s'} hne z hz hz' => ?_⟩
    obtain ⟨p, -, rfl⟩ := List.mem_map.mp hz
    obtain ⟨q, -, hq⟩ := List.mem_map.mp hz'
    exact hne (Prod.mk.inj hq).1.symm
  -- the words form a code
  have hcode : IsCode fun i => (l i).map g := by
    intro i p hp
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hp
    have hzp := ((hmem i z).mp hz).1
    obtain ⟨c, hc, hzc, hce⟩ := hat z hzp
    have hset : ∀ j, ((l j).map g).count (g z) = (c.toFinset.filter fun y => comp y.1 = j).card := by
      intro j
      rw [List.count, List.countP_map, List.countP_eq_length_filter,
        ← List.toFinset_card_of_nodup ((hlnd j).filter _)]
      refine congrArg Finset.card (Finset.ext fun y => ?_)
      simp only [List.mem_toFinset, List.mem_filter, Function.comp_apply, beq_iff_eq, hmem,
        Finset.mem_filter, Sym2.mem_toFinset]
      constructor
      · rintro ⟨⟨hy, hyj⟩, hgy⟩
        refine ⟨?_, hyj⟩
        obtain ⟨c', hc', hyc', hce'⟩ := hat y hy
        simp only [hg, hce, hce'] at hgy
        rw [← hainj c' hc' c hc hgy]
        exact hyc'
      · rintro ⟨hyc, hyj⟩
        have hy : y ∈ chordPoints D.chords := Raw.mem_points.mpr ⟨c, hc, hyc⟩
        obtain ⟨c', hc', hyc', hce'⟩ := hat y hy
        refine ⟨⟨hy, hyj⟩, ?_⟩
        simp only [hg, hce, hce', D.isValid_chords.eq_of_mem hc' hc hyc' hyc]
    rw [Finset.sum_congr rfl fun j _ => hset j,
      ← Finset.card_eq_sum_card_fiberwise fun y _ => Finset.mem_coe.mpr (Finset.mem_univ _)]
    exact Sym2.card_toFinset_of_not_isDiag _ (D.not_isDiag c hc)
  rw [Space.ofWords_of_isCode R hcode]
  rw [hW _ hcode]
  -- compare the states
  set s : Finset ℕ := D.chords.image fun c => a {c} with hs
  have hflat : (flat fun i => (l i).map g).toFinset = s := by
    ext p
    simp only [List.mem_toFinset, mem_flat, List.mem_map, hs, Finset.mem_image]
    constructor
    · rintro ⟨i, z, hz, rfl⟩
      obtain ⟨c, hc, -, hce⟩ := hat z ((hmem i z).mp hz).1
      exact ⟨c, hc, by simp only [hg, hce]⟩
    · rintro ⟨c, hc, rfl⟩
      have hz : Raw.setEnd D.chords (⟨c, hc⟩, false) ∈ chordPoints D.chords :=
        Raw.setEnd_mem_points _ _
      obtain ⟨c', hc', hzc', hce⟩ := hat _ hz
      refine ⟨comp (Raw.setEnd D.chords (⟨c, hc⟩, false)).1, _, (hmem _ _).mpr ⟨hz, rfl⟩, ?_⟩
      simp only [hg, hce, D.isValid_chords.eq_of_mem hc' hc hzc' (Raw.setEnd_mem _ _)]
  rw [hflat, Diagram.lieValue, Raw.stateSum, map_sum]
  let E : D.chords ≃ s := Equiv.ofBijective
    (fun c => ⟨a {c.1}, Finset.mem_image_of_mem (fun c => a {c}) c.2⟩)
    ⟨fun c c' h => Subtype.ext (hainj c.1 c.2 c'.1 c'.2 (congrArg Subtype.val h)), fun y => by
      obtain ⟨c, hc, h⟩ := Finset.mem_image.mp y.2
      exact ⟨⟨c, hc⟩, Subtype.ext h⟩⟩
  refine Fintype.sum_equiv (E.arrowCongr (Equiv.refl (Fin n))).symm _ _ fun σ => ?_
  rw [Raw.tensorVal, PiTensorProduct.lift.tprod, hφ]
  refine Finset.prod_congr rfl fun i _ => congrArg _ ?_
  simp only [stateOps, hl, List.flatMap_def, List.map_map, List.map_flatten, List.prod_flatten]
  refine congrArg List.prod (List.map_congr_left fun x' hx' => ?_)
  rw [Raw.strandProd_eq_of_le (show D.count x' ≤ 2 * D.degree from ?_) fun h hh =>
    Raw.stateLabel_of_notMem _ _ _ ?_]
  · rw [Raw.strandProd, map_list_prod, Function.comp_apply, Function.comp_apply,
      Function.comp_apply, List.map_map, List.map_map, List.map_map]
    refine congrArg List.prod (List.map_congr_left fun h hh => ?_)
    have hz : (x', h) ∈ chordPoints D.chords :=
      (D.mem_points_iff x' h).mpr (List.mem_range.mp (List.mem_reverse.mp hh))
    obtain ⟨c, hc, hzc, hce⟩ := hat _ hz
    have hE : a {c} ∈ s := Finset.mem_image_of_mem (fun c => a {c}) hc
    obtain ⟨p, hp, hpc⟩ : ∃ p, Raw.setEnd D.chords p = (x', h) ∧ p.1.1 = c := by
      have hm : (x', h) ∈ s(Raw.setEnd D.chords (⟨c, hc⟩, false),
          Raw.setEnd D.chords (⟨c, hc⟩, true)) := by rw [Raw.mk_setEnd]; exact hzc
      rw [Sym2.mem_iff] at hm
      rcases hm with hm | hm <;> exact ⟨_, hm.symm, rfl⟩
    simp only [Function.comp_apply, hg, hce, dif_pos hE]
    rw [(congrArg (Raw.stateLabel (Raw.setEnd D.chords) x _) hp).symm.trans
      (Raw.stateLabel_apply (Raw.setEnd_injective D.isValid_chords) x _ p), hρ]
    have hc' : p.1 = ⟨c, hc⟩ := Subtype.ext hpc
    simp only [Equiv.arrowCongr, Equiv.coe_fn_symm_mk, Equiv.refl_symm, Equiv.coe_refl,
      Function.comp_apply, id_eq, hc']
    rfl
  · exact (Finset.card_filter_le _ _).trans D.card_points_eq_two_mul_degree.le
  · rintro ⟨p, hp⟩
    have := Raw.setEnd_mem_points D.chords p
    rw [hp, D.mem_points_iff] at this
    omega

end ChordAlgebra

end Trace

end StrandChord

end
