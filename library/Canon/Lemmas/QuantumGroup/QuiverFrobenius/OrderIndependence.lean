/-
The localised algebra of a finite quiver does not depend on the order of its arrows.
-/
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.OrderChange
import Mathlib.Data.Finset.Sort
import Mathlib.GroupTheory.Perm.Sign

/-!
# Independence of the order of the arrows

* `QuantumGroup.QuiverFrobenius.exchangeEquiv`: the isomorphism for two neighbouring arrows
  exchanged.
* `QuantumGroup.QuiverFrobenius.exists_orderEquiv`: for any two orders there is an isomorphism
  preserving the quantum moment map.

Route: the source quotes the isomorphisms; here neighbours are exchanged by conjugating the
matrices of one arrow with the moment matrices of the other.
-/

noncomputable section

universe u v w

open Matrix SourceTargetQuiver

namespace QuantumGroup.QuiverFrobenius

-- The algebra structure of the quotient needs unfolding.
set_option backward.isDefEq.respectTransparency false

variable {k : Type w} [CommRing k] {q : kˣ} {Q : SourceTargetQuiver.{u, v}} [DecidableEq Q.I₀]
  {d : Q.I₀ → ℕ}

section Family

variable {B C : Type*} [Ring B] [Algebra k B] [Ring C] [Algebra k C] [DecidableEq Q.I₁]

omit [DecidableEq Q.I₁] in
/-- A homomorphism carries the moment matrix of an arrow to that of the images. -/
theorem map_arrowMoment (f : B →ₐ[k] C) (c : k) (G : Q.MatrixFamily d B)
    (Gs : ∀ e, Matrix (Fin (d (Q.s e))) (Fin (d (Q.s e))) B)
    (Gt : ∀ e, Matrix (Fin (d (Q.t e))) (Fin (d (Q.t e))) B) (v : Q.I₀) (e : Q.I₁) :
    (arrowMoment c G Gs Gt v e).map f = arrowMoment c (fun x => (G x).map f)
      (fun a => (Gs a).map f) (fun a => (Gt a).map f) v e := by
  have ha : ∀ {x : Q.I₀} (h : x = v) (M : Matrix (Fin (d x)) (Fin (d x)) B),
      (atVertexMatrix h M).map f = atVertexMatrix h (M.map f) := fun h M =>
    (Matrix.submatrix_map _ _ _ _).symm
  unfold arrowMoment
  split_ifs <;> simp only [Matrix.map_mul, ha, map_sourceFactor, map_targetFactor, map_one_matrix]

variable {β : Braiding B d} (φ : β.MovingMatrices) {e : Q.I₁} (G : Q.MatrixFamily d B)
  (Gs : ∀ e, Matrix (Fin (d (Q.s e))) (Fin (d (Q.s e))) B)
  (Gt : ∀ e, Matrix (Fin (d (Q.t e))) (Fin (d (Q.t e))) B) (v : Q.I₀) (c : k)

/-- Conjugating another arrow does not change the moment matrix of an arrow. -/
theorem arrowMoment_arrowGauge_of_ne {a : Q.I₁} (h : a ≠ e) :
    arrowMoment c (arrowGauge φ e G) (endGauge φ e Q.s Gs) (endGauge φ e Q.t Gt) v a =
      arrowMoment c G Gs Gt v a := by
  simp only [arrowMoment, sourceFactor_arrowGauge, targetFactor_arrowGauge,
    endGauge_of_ne φ e _ _ h]

/-- The moment matrix of a conjugated arrow is conjugated. -/
theorem arrowMoment_arrowGauge_self :
    arrowMoment c (arrowGauge φ e G) (endGauge φ e Q.s Gs) (endGauge φ e Q.t Gt) v e =
      φ.gauge (arrowMoment c G Gs Gt v e) := by
  have ha : ∀ {x : Q.I₀} (h : x = v) (M : Matrix (Fin (d x)) (Fin (d x)) B),
      atVertexMatrix h (φ.gauge M) = φ.gauge (atVertexMatrix h M) := by
    intro x h M
    subst h
    rfl
  simp only [arrowMoment, sourceFactor_arrowGauge, targetFactor_arrowGauge,
    endGauge_of_eq φ e _ _ rfl]
  split_ifs <;> simp only [ha, gauge_mul, gauge_one]

end Family

section Map

variable {B C : Type*} [Ring B] [Algebra k B] [Ring C] [Algebra k C] (f : B →ₐ[k] C)
  {G : Q.MatrixFamily d B} {G' : Q.MatrixFamily d C}
  {Gs : ∀ e, Matrix (Fin (d (Q.s e))) (Fin (d (Q.s e))) B}
  {Gt : ∀ e, Matrix (Fin (d (Q.t e))) (Fin (d (Q.t e))) B}
  {Gs' : ∀ e, Matrix (Fin (d (Q.s e))) (Fin (d (Q.s e))) C}
  {Gt' : ∀ e, Matrix (Fin (d (Q.t e))) (Fin (d (Q.t e))) C}

/-- A homomorphism carries the moment matrices of a family to those of the image family. -/
theorem map_arrowMoment_of_map (hG : ∀ x, (G x).map f = G' x)
    (hs : ∀ e, Gs e * sourceFactor ((q : k) - ↑q⁻¹) G e = 1)
    (hs' : ∀ e, sourceFactor ((q : k) - ↑q⁻¹) G' e * Gs' e = 1)
    (ht : ∀ e, Gt e * targetFactor ((q : k) - ↑q⁻¹) G e = 1)
    (ht' : ∀ e, targetFactor ((q : k) - ↑q⁻¹) G' e * Gt' e = 1) (v : Q.I₀) (e : Q.I₁) :
    (arrowMoment ((q : k) - ↑q⁻¹) G Gs Gt v e).map f =
      arrowMoment ((q : k) - ↑q⁻¹) G' Gs' Gt' v e := by
  have e1 : (fun x => (G x).map f) = G' := funext hG
  have e2 : (fun a => (Gs a).map f) = Gs' := funext fun a =>
    left_inv_eq_right_inv (by rw [← e1, ← map_sourceFactor, ← Matrix.map_mul, hs, map_one_matrix])
      (hs' a)
  have e3 : (fun a => (Gt a).map f) = Gt' := funext fun a =>
    left_inv_eq_right_inv (by rw [← e1, ← map_targetFactor, ← Matrix.map_mul, ht, map_one_matrix])
      (ht' a)
  rw [map_arrowMoment, e1, e2, e3]

variable [DecidableEq Q.I₁] {β : Braiding B d} {γ : Braiding C d} (φ : β.MovingMatrices)
  (ψ : γ.MovingMatrices) {e : Q.I₁}

omit [DecidableEq Q.I₀] [DecidableEq Q.I₁] in
/-- A homomorphism carries an inverse matrix of a family to that of the image. -/
theorem map_matInv (h : ∀ v, (φ.mat v).map f = ψ.mat v) (v : Q.I₀) :
    (φ.matInv v).map f = ψ.matInv v :=
  left_inv_eq_right_inv (by rw [← h, ← Matrix.map_mul, φ.matInv_mat, map_one_matrix])
    (ψ.mat_matInv v)

omit [DecidableEq Q.I₀] [DecidableEq Q.I₁] in
/-- A homomorphism carries a conjugate to a conjugate. -/
theorem map_gauge {r c : Q.I₀} (P : Matrix (Fin (d r)) (Fin (d c)) B)
    (h : ∀ v, (φ.mat v).map f = ψ.mat v) :
    (φ.gauge P).map f = ψ.gauge (P.map f) := by
  simp only [Braiding.MovingMatrices.gauge, Matrix.map_mul, h, map_matInv f φ ψ h]

omit [DecidableEq Q.I₀] in
/-- Conjugating by matrices and then by their inverses gives back the family. -/
theorem map_arrowGauge_cancel (hmat : ∀ v, (φ.mat v).map f = ψ.matInv v)
    (hG : ∀ x, (G x).map f = arrowGauge ψ e G' x) (x : Q.I₁ ⊕ Q.I₁) :
    (arrowGauge φ e G x).map f = G' x := by
  by_cases hx : Sum.elim id id x = e
  · rw [arrowGauge_of_eq φ e hx, map_gauge f φ ψ.flip _ hmat, hG, arrowGauge_of_eq ψ e hx]
    simp only [Braiding.MovingMatrices.gauge, Braiding.MovingMatrices.flip, Matrix.mul_assoc,
      ψ.matInv_mat, Matrix.mul_one]
    rw [← Matrix.mul_assoc, ψ.matInv_mat, Matrix.one_mul]
  · rw [arrowGauge_of_ne φ e hx, hG, arrowGauge_of_ne ψ e hx]

end Map

section Exchange

open DetLocalizedQuantumQuiverAlgebra

/-- The inverses of the source factors in the localised algebra. -/
abbrev sourceInverse [LinearOrder Q.I₁] (e : Q.I₁) :
    Matrix (Fin (d (Q.s e))) (Fin (d (Q.s e))) (DetLocalizedQuantumQuiverAlgebra q Q d) :=
  Ring.inverse (sourceFactor ((q : k) - ↑q⁻¹) (gen q Q d) e)

/-- The inverses of the target factors in the localised algebra. -/
abbrev targetInverse [LinearOrder Q.I₁] (e : Q.I₁) :
    Matrix (Fin (d (Q.t e))) (Fin (d (Q.t e))) (DetLocalizedQuantumQuiverAlgebra q Q d) :=
  Ring.inverse (targetFactor ((q : k) - ↑q⁻¹) (gen q Q d) e)

/-- The moment matrices of an arrow in the localised algebra. -/
abbrev genMoment [LinearOrder Q.I₁] (f : Q.I₁) :
    (stdBraiding (DetLocalizedQuantumQuiverAlgebra q Q d) q d).MovingMatrices :=
  momentMatrices (DetLocalizedQuantumQuiverAlgebra.isLocalizedFamily_gen (q := q) (Q := Q) (d := d))
    f

variable (o o' : LinearOrder Q.I₁) {B : Type*} [Ring B] [Algebra k B]

/-- The homomorphism of a localised family. -/
abbrev familyHom [LinearOrder Q.I₁] {G : Q.MatrixFamily d B}
    {Gs : ∀ e, Matrix (Fin (d (Q.s e))) (Fin (d (Q.s e))) B}
    {Gt : ∀ e, Matrix (Fin (d (Q.t e))) (Fin (d (Q.t e))) B} (h : IsLocalizedFamily q G Gs Gt) :
    DetLocalizedQuantumQuiverAlgebra q Q d →ₐ[k] B :=
  lift G h.toIsQuiverFamily fun x => by
    have hu := fun e => (isUnit_factors_iff h.toIsQuiverFamily e).1
      ⟨isUnit_iff_exists.2 ⟨_, h.source_mul e, h.mul_source e⟩,
        isUnit_iff_exists.2 ⟨_, h.target_mul e, h.mul_target e⟩⟩
    rcases x with e | e
    exacts [(hu e).1, (hu e).2]

theorem familyHom_gen [LinearOrder Q.I₁] {G : Q.MatrixFamily d B}
    {Gs : ∀ e, Matrix (Fin (d (Q.s e))) (Fin (d (Q.s e))) B}
    {Gt : ∀ e, Matrix (Fin (d (Q.t e))) (Fin (d (Q.t e))) B} (h : IsLocalizedFamily q G Gs Gt)
    (x : Q.I₁ ⊕ Q.I₁) : (gen q Q d x).map (familyHom h) = G x :=
  Matrix.ext fun i j => lift_gen _ _ _ x i j

variable {e f : Q.I₁}

/-- `o'` is `o` with `f` and the arrow `e` before it exchanged. -/
structure IsExchange [DecidableEq Q.I₁] (e f : Q.I₁) : Prop where
  lt : o.lt e f
  adjacent : ∀ g, g ≠ e → g ≠ f → (o.lt e g ↔ o.lt f g)
  swap : ∀ a b, o'.lt a b ↔ o.lt (Equiv.swap e f a) (Equiv.swap e f b)

variable {o o'} [DecidableEq Q.I₁] (hx : IsExchange o o' e f)

include hx

omit [DecidableEq Q.I₀] in
theorem IsExchange.ne : e ≠ f := fun E => by
  have h := hx.lt
  rw [E] at h
  exact @lt_irrefl Q.I₁ o.toPartialOrder.toPreorder f h

omit [DecidableEq Q.I₀] in
theorem IsExchange.lt_symm : o'.lt f e := by
  rw [hx.swap, Equiv.swap_apply_right, Equiv.swap_apply_left]
  exact hx.lt

omit [DecidableEq Q.I₀] in
theorem IsExchange.swap_symm (a b : Q.I₁) :
    o.lt a b ↔ o'.lt (Equiv.swap e f a) (Equiv.swap e f b) := by
  rw [hx.swap, Equiv.swap_apply_self, Equiv.swap_apply_self]

omit [DecidableEq Q.I₀] in
theorem IsExchange.adjacent_symm (g : Q.I₁) (he : g ≠ e) (hf : g ≠ f) :
    o'.lt e g ↔ o'.lt f g := by
  rw [hx.swap, hx.swap, Equiv.swap_apply_left, Equiv.swap_apply_right,
    Equiv.swap_apply_of_ne_of_ne he hf]
  exact (hx.adjacent g he hf).symm

variable {G : Q.MatrixFamily d B} {Gs : ∀ e, Matrix (Fin (d (Q.s e))) (Fin (d (Q.s e))) B}
  {Gt : ∀ e, Matrix (Fin (d (Q.t e))) (Fin (d (Q.t e))) B}

/-- Out of the algebra of the old order, into any family of the new one. -/
theorem exists_forth (h : @IsLocalizedFamily k _ q B _ _ Q _ o' d G Gs Gt) :
    ∃ φ : @DetLocalizedQuantumQuiverAlgebra k _ q Q d _ o →ₐ[k] B,
      (∀ x, (@gen k _ q Q d _ o x).map φ = arrowGauge (momentMatrices h f).flip e G x) ∧
      ∀ v a, (arrowMoment ((q : k) - ↑q⁻¹) (@gen k _ q Q d _ o) (@sourceInverse k _ q Q _ d o)
          (@targetInverse k _ q Q _ d o) v a).map φ =
        arrowMoment ((q : k) - ↑q⁻¹) (arrowGauge (momentMatrices h f).flip e G)
          (endGauge (momentMatrices h f).flip e Q.s Gs)
          (endGauge (momentMatrices h f).flip e Q.t Gt) v a := by
  have h' := IsLocalizedFamily.exchange' (o' := o) (o := o') h hx.swap_symm hx.adjacent_symm
    hx.lt_symm
  let _ := o
  refine ⟨familyHom h', familyHom_gen h', fun v a => map_arrowMoment_of_map _ (familyHom_gen h')
    (DetLocalizedQuantumQuiverAlgebra.isLocalizedFamily_gen (q := q) (Q := Q) (d := d)).mul_source
    h'.source_mul
    (DetLocalizedQuantumQuiverAlgebra.isLocalizedFamily_gen (q := q) (Q := Q) (d := d)).mul_target
    h'.target_mul v a⟩

/-- Out of the algebra of the new order, into any family of the old one. -/
theorem exists_back (h : @IsLocalizedFamily k _ q B _ _ Q _ o d G Gs Gt) :
    ∃ φ : @DetLocalizedQuantumQuiverAlgebra k _ q Q d _ o' →ₐ[k] B,
      (∀ x, (@gen k _ q Q d _ o' x).map φ = arrowGauge (momentMatrices (o := o) h f) e G x) ∧
      ∀ v a, (arrowMoment ((q : k) - ↑q⁻¹) (@gen k _ q Q d _ o') (@sourceInverse k _ q Q _ d o')
          (@targetInverse k _ q Q _ d o') v a).map φ =
        arrowMoment ((q : k) - ↑q⁻¹) (arrowGauge (momentMatrices (o := o) h f) e G)
          (endGauge (momentMatrices (o := o) h f) e Q.s Gs)
          (endGauge (momentMatrices (o := o) h f) e Q.t Gt) v a := by
  have h' := IsLocalizedFamily.exchange (o' := o') (o := o) h hx.swap hx.adjacent hx.lt
  let _ := o'
  refine ⟨familyHom h', familyHom_gen h', fun v a => map_arrowMoment_of_map _ (familyHom_gen h')
    (DetLocalizedQuantumQuiverAlgebra.isLocalizedFamily_gen (q := q) (Q := Q) (d := d)).mul_source
    h'.source_mul
    (DetLocalizedQuantumQuiverAlgebra.isLocalizedFamily_gen (q := q) (Q := Q) (d := d)).mul_target
    h'.target_mul v a⟩

/-- The moment matrices of the exchanged arrow in the two orders, multiplied with those of the
other. -/
theorem map_genMoment_back (χ : @DetLocalizedQuantumQuiverAlgebra k _ q Q d _ o' →ₐ[k] B)
    (h : @IsLocalizedFamily k _ q B _ _ Q _ o d G Gs Gt)
    (hχ : ∀ v a, (arrowMoment ((q : k) - ↑q⁻¹) (@gen k _ q Q d _ o') (@sourceInverse k _ q Q _ d o')
          (@targetInverse k _ q Q _ d o') v a).map χ =
        arrowMoment ((q : k) - ↑q⁻¹) (arrowGauge (momentMatrices (o := o) h f) e G)
          (endGauge (momentMatrices (o := o) h f) e Q.s Gs)
          (endGauge (momentMatrices (o := o) h f) e Q.t Gt) v a) (v : Q.I₀) :
    ((@genMoment k _ q Q _ d o' f).mat v).map χ = (momentMatrices (o := o) h f).mat v := by
  exact (hχ v f).trans (arrowMoment_arrowGauge_of_ne _ G Gs Gt v _ hx.ne.symm)

/-- The moment matrices of the exchanged arrow under a homomorphism out of the old order. -/
theorem map_genMoment_forth (ψ : @DetLocalizedQuantumQuiverAlgebra k _ q Q d _ o →ₐ[k] B)
    (h : @IsLocalizedFamily k _ q B _ _ Q _ o' d G Gs Gt)
    (hψ : ∀ v a, (arrowMoment ((q : k) - ↑q⁻¹) (@gen k _ q Q d _ o) (@sourceInverse k _ q Q _ d o)
          (@targetInverse k _ q Q _ d o) v a).map ψ =
        arrowMoment ((q : k) - ↑q⁻¹) (arrowGauge (momentMatrices h f).flip e G)
          (endGauge (momentMatrices h f).flip e Q.s Gs)
          (endGauge (momentMatrices h f).flip e Q.t Gt) v a) (v : Q.I₀) :
    ((@genMoment k _ q Q _ d o f).mat v).map ψ = (momentMatrices h f).mat v :=
  (hψ v f).trans (arrowMoment_arrowGauge_of_ne _ G Gs Gt v _ hx.ne.symm)

/-- **Two orders exchanging neighbours give isomorphic algebras, with the images of the moment
matrices determined.** -/
theorem exists_exchangeEquiv :
    ∃ φ : @DetLocalizedQuantumQuiverAlgebra k _ q Q d _ o ≃ₐ[k]
        @DetLocalizedQuantumQuiverAlgebra k _ q Q d _ o',
      ∀ v a, (arrowMoment ((q : k) - ↑q⁻¹) (@gen k _ q Q d _ o) (@sourceInverse k _ q Q _ d o)
          (@targetInverse k _ q Q _ d o) v a).map φ.toAlgHom =
        if a = e then (@genMoment k _ q Q _ d o' f).flip.gauge
          (arrowMoment ((q : k) - ↑q⁻¹) (@gen k _ q Q d _ o') (@sourceInverse k _ q Q _ d o')
            (@targetInverse k _ q Q _ d o') v e)
        else arrowMoment ((q : k) - ↑q⁻¹) (@gen k _ q Q d _ o') (@sourceInverse k _ q Q _ d o')
          (@targetInverse k _ q Q _ d o') v a := by
  have fo := @DetLocalizedQuantumQuiverAlgebra.isLocalizedFamily_gen k _ q Q _ d o
  have fo' := @DetLocalizedQuantumQuiverAlgebra.isLocalizedFamily_gen k _ q Q _ d o'
  obtain ⟨ψ, hψ, hψm⟩ := exists_forth hx fo'
  obtain ⟨χ, hχ, hχm⟩ := exists_back hx fo
  have h1 := map_genMoment_back hx χ fo hχm
  have h2 := map_genMoment_forth hx ψ fo' hψm
  have hχψ : χ.comp ψ = AlgHom.id k _ := by
    refine (let _ := o; algHom_ext) fun x i j => ?_
    have e1 : (arrowGauge (@genMoment k _ q Q _ d o' f).flip e (@gen k _ q Q d _ o') x).map χ =
        @gen k _ q Q d _ o x :=
      map_arrowGauge_cancel χ (@genMoment k _ q Q _ d o' f).flip (@genMoment k _ q Q _ d o f)
        (fun v => map_matInv χ _ _ h1 v) hχ x
    rw [← hψ x] at e1
    exact congrFun (congrFun e1 i) j
  have hψχ : ψ.comp χ = AlgHom.id k _ := by
    refine (let _ := o'; algHom_ext) fun x i j => ?_
    have e1 : (arrowGauge (@genMoment k _ q Q _ d o f) e (@gen k _ q Q d _ o) x).map ψ =
        @gen k _ q Q d _ o' x :=
      map_arrowGauge_cancel ψ (@genMoment k _ q Q _ d o f) (@genMoment k _ q Q _ d o' f).flip
        h2 hψ x
    rw [← hχ x] at e1
    exact congrFun (congrFun e1 i) j
  refine ⟨AlgEquiv.ofAlgHom ψ χ hψχ hχψ, fun v a => ?_⟩
  refine (hψm v a).trans ?_
  split_ifs with ha
  · subst ha
    exact arrowMoment_arrowGauge_self _ _ _ _ v _
  · exact arrowMoment_arrowGauge_of_ne _ _ _ _ v _ ha

omit [DecidableEq Q.I₀] in
/-- The descending list of the arrows of the new order, and the two exchanged in it. -/
theorem IsExchange.sort_reverse [Fintype Q.I₁] :
    ∃ l₁ l₂ : List Q.I₁, (∀ a ∈ l₁ ++ l₂, a ≠ e ∧ a ≠ f) ∧
      (letI := o; (Finset.univ : Finset Q.I₁).sort.reverse) = l₁ ++ f :: e :: l₂ ∧
      (letI := o'; (Finset.univ : Finset Q.I₁).sort.reverse) = l₁ ++ e :: f :: l₂ := by
  set L := (letI := o; (Finset.univ : Finset Q.I₁).sort.reverse)
  set L' := (letI := o'; (Finset.univ : Finset Q.I₁).sort.reverse)
  have hp : L.Pairwise fun a b => o.lt b a :=
    let _ := o; List.pairwise_reverse.2 (Finset.sortedLT_sort _).pairwise
  have hp' : L'.Pairwise fun a b => o'.lt b a :=
    let _ := o'; List.pairwise_reverse.2 (Finset.sortedLT_sort _).pairwise
  have hm : ∀ a, a ∈ L := fun a => by simp [L]
  have hm' : ∀ a, a ∈ L' := fun a => by simp [L']
  have hnd : L.Nodup := by simp [L]
  obtain ⟨l, l₂, hl⟩ := List.mem_iff_append.1 (hm e)
  rw [hl] at hp hm hnd
  obtain ⟨-, hpe, hlt⟩ := List.pairwise_append.1 hp
  have hf : f ∈ l := by
    rcases List.mem_append.1 (hm f) with h | h
    · exact h
    · rcases List.mem_cons.1 h with h | h
      · exact absurd h hx.ne.symm
      · have h1 := (List.pairwise_cons.1 hpe).1 f h
        exact absurd hx.lt (@lt_asymm Q.I₁ o.toPartialOrder.toPreorder _ _ h1)
  obtain ⟨l₁, m, rfl⟩ := List.mem_iff_append.1 hf
  have hm0 : m = [] := by
    cases m with
    | nil => rfl
    | cons g m =>
      obtain ⟨hpl, -, -⟩ := List.pairwise_append.1 hp
      have hgf : o.lt g f :=
        (List.pairwise_cons.1 (List.pairwise_append.1 hpl).2.1).1 g List.mem_cons_self
      have heg : o.lt e g := hlt g (by simp) e List.mem_cons_self
      have hge : g ≠ e := fun E => by
        rw [E] at heg
        exact @lt_irrefl Q.I₁ o.toPartialOrder.toPreorder e heg
      have hgf' : g ≠ f := fun E => by
        rw [E] at hgf
        exact @lt_irrefl Q.I₁ o.toPartialOrder.toPreorder f hgf
      exact absurd ((hx.adjacent g hge hgf').1 heg)
        (@lt_asymm Q.I₁ o.toPartialOrder.toPreorder _ _ hgf)
  subst hm0
  have hl' : L = l₁ ++ f :: e :: l₂ := by rw [hl, List.append_assoc]; rfl
  rw [show (l₁ ++ [f]) ++ e :: l₂ = l₁ ++ f :: e :: l₂ by simp] at hnd
  have hne : ∀ a ∈ l₁ ++ l₂, a ≠ e ∧ a ≠ f := by
    intro a ha
    simp only [List.nodup_append, List.nodup_cons, List.mem_cons, not_or] at hnd
    obtain ⟨-, ⟨⟨hfe, hf2⟩, he2, -⟩, hdis⟩ := hnd
    rcases List.mem_append.1 ha with h | h
    · exact ⟨hdis a h e (Or.inr (Or.inl rfl)), hdis a h f (Or.inl rfl)⟩
    · exact ⟨fun E => he2 (E ▸ h), fun E => hf2 (E ▸ h)⟩
  have hsw : L.map (Equiv.swap e f) = l₁ ++ e :: f :: l₂ := by
    have hid : ∀ l : List Q.I₁, (∀ a ∈ l, a ≠ e ∧ a ≠ f) → l.map (Equiv.swap e f) = l := fun l h =>
      (List.map_congr_left fun a ha => Equiv.swap_apply_of_ne_of_ne (h a ha).1 (h a ha).2).trans
        (List.map_id l)
    rw [hl', List.map_append, List.map_cons, List.map_cons, Equiv.swap_apply_right,
      Equiv.swap_apply_left, hid _ fun a ha => hne a (List.mem_append_left _ ha),
      hid _ fun a ha => hne a (List.mem_append_right _ ha)]
  refine ⟨l₁, l₂, hne, hl', ?_⟩
  rw [← hsw]
  have : Std.Irrefl (fun a b : Q.I₁ => o'.lt b a) :=
    ⟨fun a => @lt_irrefl Q.I₁ o'.toPartialOrder.toPreorder a⟩
  have : Std.Asymm (fun a b : Q.I₁ => o'.lt b a) :=
    ⟨fun a b => @lt_asymm Q.I₁ o'.toPartialOrder.toPreorder b a⟩
  refine List.Pairwise.eq_of_mem_iff hp' (List.pairwise_map.2 ?_) fun a =>
    iff_of_true (hm' a) (List.mem_map.2 ⟨Equiv.swap e f a, by rw [hl]; exact hm _,
      Equiv.swap_apply_self e f a⟩)
  rw [hl]
  exact hp.imp fun {a b} h => (hx.swap_symm b a).1 h

/-- **Exchanging neighbours keeps the quantum moment map.** -/
theorem exists_exchangeEquiv_momentProduct [Fintype Q.I₁] :
    ∃ φ : @DetLocalizedQuantumQuiverAlgebra k _ q Q d _ o ≃ₐ[k]
        @DetLocalizedQuantumQuiverAlgebra k _ q Q d _ o',
      ∀ v, (@momentMap k _ q Q d _ o _ v).map φ.toAlgHom = @momentMap k _ q Q d _ o' _ v := by
  obtain ⟨φ, hφ⟩ := exists_exchangeEquiv (k := k) (q := q) (d := d) hx
  refine ⟨φ, fun v => ?_⟩
  obtain ⟨l₁, l₂, hne, hl, hl'⟩ := hx.sort_reverse
  set M := arrowMoment ((q : k) - ↑q⁻¹) (@gen k _ q Q d _ o) (@sourceInverse k _ q Q _ d o)
    (@targetInverse k _ q Q _ d o) v
  set M' := arrowMoment ((q : k) - ↑q⁻¹) (@gen k _ q Q d _ o') (@sourceInverse k _ q Q _ d o')
    (@targetInverse k _ q Q _ d o') v
  simp only [momentMap_eq]
  show ((letI := o; (Finset.univ : Finset Q.I₁).sort.reverse).map M).prod.map φ.toAlgHom =
    ((letI := o'; (Finset.univ : Finset Q.I₁).sort.reverse).map M').prod
  rw [hl, hl', ← AlgHom.mapMatrix_apply, map_list_prod, List.map_map]
  have hsame : ∀ l : List Q.I₁, (∀ a ∈ l, a ≠ e ∧ a ≠ f) →
      l.map (φ.toAlgHom.mapMatrix ∘ M) = l.map M' := fun l h => List.map_congr_left fun a ha => by
    rw [Function.comp_apply, AlgHom.mapMatrix_apply, hφ, if_neg (h a ha).1]
  have hf : φ.toAlgHom.mapMatrix (M f) = M' f := by
    rw [AlgHom.mapMatrix_apply, hφ, if_neg hx.ne.symm]
  have he : φ.toAlgHom.mapMatrix (M e) =
      (@genMoment k _ q Q _ d o' f).matInv v * M' e * (@genMoment k _ q Q _ d o' f).mat v := by
    rw [AlgHom.mapMatrix_apply, hφ, if_pos rfl]
    rfl
  have hM : (@genMoment k _ q Q _ d o' f).mat v = M' f := rfl
  have hmm := (@genMoment k _ q Q _ d o' f).mat_matInv v
  rw [hM] at hmm he
  simp only [List.map_append, List.map_cons, List.prod_append, List.prod_cons,
    hsame _ fun a ha => hne a (List.mem_append_left _ ha),
    hsame _ fun a ha => hne a (List.mem_append_right _ ha), Function.comp_apply, hf, he]
  rw [← mul_assoc (M' f), ← mul_assoc (M' f), ← mul_assoc (M' f), hmm, one_mul,
    mul_assoc (M' e)]

end Exchange

section Orders

variable [Fintype Q.I₁]

/-- The order pulled back from a numbering of the arrows. -/
abbrev numberedOrder {n : ℕ} (σ : Q.I₁ ≃ Fin n) : LinearOrder Q.I₁ :=
  LinearOrder.lift' σ σ.injective

/-- **The localised algebra of a finite quiver is independent of the order of the arrows,
compatibly with the quantum moment map.** -/
theorem exists_orderEquiv (o o' : LinearOrder Q.I₁) :
    ∃ φ : @DetLocalizedQuantumQuiverAlgebra k _ q Q d _ o ≃ₐ[k]
        @DetLocalizedQuantumQuiverAlgebra k _ q Q d _ o',
      ∀ v, (@DetLocalizedQuantumQuiverAlgebra.momentMap k _ q Q d _ o _ v).map φ.toAlgHom =
        @DetLocalizedQuantumQuiverAlgebra.momentMap k _ q Q d _ o' _ v := by
  classical
  let P : LinearOrder Q.I₁ → LinearOrder Q.I₁ → Prop := fun o o' =>
    ∃ φ : @DetLocalizedQuantumQuiverAlgebra k _ q Q d _ o ≃ₐ[k]
        @DetLocalizedQuantumQuiverAlgebra k _ q Q d _ o',
      ∀ v, (@DetLocalizedQuantumQuiverAlgebra.momentMap k _ q Q d _ o _ v).map φ.toAlgHom =
        @DetLocalizedQuantumQuiverAlgebra.momentMap k _ q Q d _ o' _ v
  have hrefl : ∀ o, P o o := fun o =>
    ⟨AlgEquiv.refl, fun v => Matrix.ext fun _ _ => rfl⟩
  have htrans : ∀ o₁ o₂ o₃, P o₁ o₂ → P o₂ o₃ → P o₁ o₃ := by
    rintro o₁ o₂ o₃ ⟨φ, hφ⟩ ⟨ψ, hψ⟩
    exact ⟨φ.trans ψ, fun v => by rw [← hψ v, ← hφ v]; rfl⟩
  have hnum : ∀ o : LinearOrder Q.I₁, ∃ σ : Q.I₁ ≃ Fin (Fintype.card Q.I₁), o = numberedOrder σ := by
    intro o
    let ρ := (let _ := o; (Fintype.orderIsoFinOfCardEq Q.I₁ rfl).symm)
    exact ⟨ρ.toEquiv, LinearOrder.ext fun a b => ρ.le_iff_le.symm⟩
  suffices key : ∀ (n : ℕ) (π : Equiv.Perm (Fin n)) (σ : Q.I₁ ≃ Fin n),
      P (numberedOrder σ) (numberedOrder (σ.trans π)) by
    obtain ⟨σ, rfl⟩ := hnum o
    obtain ⟨τ, rfl⟩ := hnum o'
    have e : σ.trans (σ.symm.trans τ) = τ := by ext; simp
    have h := key _ (σ.symm.trans τ) σ
    rwa [e] at h
  intro n
  cases n with
  | zero => intro π σ; rw [Subsingleton.elim (σ.trans π) σ]; exact hrefl _
  | succ n =>
    intro π
    have hπ : π ∈ Submonoid.closure (Set.range fun i : Fin n => Equiv.swap i.castSucc i.succ) := by
      rw [Equiv.Perm.mclosure_swap_castSucc_succ]; trivial
    induction hπ using Submonoid.closure_induction with
    | one => intro σ; rw [show σ.trans (1 : Equiv.Perm (Fin (n + 1))) = σ from Equiv.ext fun _ => rfl]; exact hrefl _
    | mul a b _ _ ha hb =>
      intro σ
      refine htrans _ _ _ (hb σ) ?_
      exact ha (σ.trans b)
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      intro σ
      refine exists_exchangeEquiv_momentProduct (e := σ.symm i.castSucc) (f := σ.symm i.succ)
        (o := numberedOrder σ) (o' := numberedOrder (σ.trans (Equiv.swap i.castSucc i.succ)))
        ⟨?_, fun g hge hgf => ?_, fun a b => ?_⟩
      · show σ (σ.symm i.castSucc) < σ (σ.symm i.succ)
        simp
      · show σ (σ.symm i.castSucc) < σ g ↔ σ (σ.symm i.succ) < σ g
        have h1 : σ g ≠ i.castSucc := fun E => hge (by rw [← E, Equiv.symm_apply_apply])
        have h2 : σ g ≠ i.succ := fun E => hgf (by rw [← E, Equiv.symm_apply_apply])
        rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        simp only [ne_eq, Fin.ext_iff, Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at h1 h2 ⊢
        omega
      · show Equiv.swap i.castSucc i.succ (σ a) < Equiv.swap i.castSucc i.succ (σ b) ↔ _
        have hc : ∀ a, σ (Equiv.swap (σ.symm i.castSucc) (σ.symm i.succ) a) =
            Equiv.swap i.castSucc i.succ (σ a) := fun a => by
          rw [σ.injective.map_swap, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        rw [← hc, ← hc]
        rfl

end Orders

end QuantumGroup.QuiverFrobenius

end
