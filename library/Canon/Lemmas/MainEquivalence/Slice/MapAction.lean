import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.LeftFibration
import Canon.Lemmas.MainEquivalence.Separated.TorusAction

/-!
# A torus that acts on the maps from a point

Let `A` be a point of a prestack in groupoids, and let a torus act on the maps from `A` to all
points.  Let `a : A ⟶ υ` be a map and `b` a structure on `υ` that pushes forward along maps.
Suppose that the torus moves pairs that come from `(a, b)` along a map to pairs that come from
`(a, b)` along exactly one map.  Then it acts on the spectrum of the algebra of `υ`.

## Main definitions and results

* `MainEquivalence.MapAction`: a torus that acts on the maps from a point.
* `MainEquivalence.MapAction.action`: its action on the spectrum of an algebra.
* `MainEquivalence.MapAction.finite_invariants`: finiteness of the invariant functions.
-/

universe u w

open CategoryTheory DerivedGeometry
open scoped PowerSeries LaurentSeries

noncomputable section

namespace DerivedGeometry.ClassicalPrestack

variable {k : Type u} [CommRing k] (P : ClassicalPrestack k)

/-- A point pushes forward along each map of algebras. -/
theorem exists_lift_equiv (A : P.obj) {S : Type u} [CommRing S] [Algebra k S]
    (f : P.p.obj A →ₐ[k] S) : ∃ (B : P.obj) (e : P.p.obj B ≃ₐ[k] S) (m : A ⟶ B),
      ∀ a, e ((P.p.map m).hom a) = f a := by
  obtain ⟨B, m, hm⟩ := P.exists_lift A (CommAlgCat.ofHom f)
  have h : P.p.obj B = CommAlgCat.of k S := IsHomLift.codomain_eq P.p (CommAlgCat.ofHom f) m
  refine ⟨B, CommAlgCat.algEquivOfIso (eqToIso h), m, fun a => ?_⟩
  exact congrArg (fun g : P.p.obj A ⟶ CommAlgCat.of k S => g.hom a)
    ((IsHomLift.fac P.p (CommAlgCat.ofHom f) m).trans (Category.id_comp _)).symm

/-- Maps from a point factor through each other along each factorisation of their maps of algebras.
-/
theorem exists_comp_eq {A B C : P.obj} (m : A ⟶ B) (n : A ⟶ C) {S T : Type u} [CommRing S]
    [Algebra k S] [CommRing T] [Algebra k T] (e : P.p.obj B ≃ₐ[k] S) (e' : P.p.obj C ≃ₐ[k] T)
    (φ : S →ₐ[k] T) (h : ∀ a, e' ((P.p.map n).hom a) = φ (e ((P.p.map m).hom a))) :
    ∃ χ : B ⟶ C, (∀ b, e' ((P.p.map χ).hom b) = φ (e b)) ∧ m ≫ χ = n := by
  obtain ⟨χ, ⟨hχ, hm⟩, -⟩ := P.existsUnique_factor m n
    (CommAlgCat.ofHom (e'.symm.toAlgHom.comp (φ.comp e.toAlgHom)))
    (CommAlgCat.hom_ext (AlgHom.ext fun a => (e'.symm_apply_eq.mpr (h a).symm)))
  refine ⟨χ, fun b => ?_, hm⟩
  rw [hχ]
  exact e'.apply_symm_apply _

end DerivedGeometry.ClassicalPrestack

namespace MainEquivalence

/-- The torus with characters `Λ` acts on the maps from a point of a prestack in groupoids. -/
structure MapAction {k : Type u} [CommRing k] (P : ClassicalPrestack k) (A : P.obj) (Λ : Type u)
    [AddCommGroup Λ] where
  /-- The action of a point of the torus. -/
  move {ρ : P.obj} (t : Multiplicative Λ →* P.p.obj ρ) (m : A ⟶ ρ) : A ⟶ ρ
  one_move {ρ : P.obj} (m : A ⟶ ρ) : move 1 m = m
  mul_move {ρ : P.obj} (t t' : Multiplicative Λ →* P.p.obj ρ) (m : A ⟶ ρ) :
    move (t * t') m = move t (move t' m)
  move_comp {ρ ρ' : P.obj} (t : Multiplicative Λ →* P.p.obj ρ) (m : A ⟶ ρ) (f : ρ ⟶ ρ') :
    move t m ≫ f = move (((P.p.map f).hom : _ →* _).comp t) (m ≫ f)

namespace MapAction

variable {k : Type u} [CommRing k] {P : ClassicalPrestack k} {A : P.obj} {Λ : Type u}
  [AddCommGroup Λ] (S : MapAction P A Λ) {K : P.obj ⥤ Type w} {υ : P.obj} {a : A ⟶ υ}
  {b : K.obj υ}

/-- The point `t` of the torus moves the pair that comes from `(a, b)` along `m` to the one that
comes along `l`. -/
structure Moves (a : A ⟶ υ) (b : K.obj υ) {ρ : P.obj} (t : Multiplicative Λ →* P.p.obj ρ)
    (m l : υ ⟶ ρ) : Prop where
  left : a ≫ l = S.move t (a ≫ m)
  right : K.map l b = K.map m b

variable (h : ∀ ⦃ρ : P.obj⦄ (t : Multiplicative Λ →* P.p.obj ρ) (m : υ ⟶ ρ),
  ∃! l, S.Moves a b t m l)

include h in
/-- The action is natural. -/
theorem Moves.map_eq {ρ ρ' : P.obj} {t : Multiplicative Λ →* P.p.obj ρ} {m l : υ ⟶ ρ}
    (hl : S.Moves a b t m l) {t' : Multiplicative Λ →* P.p.obj ρ'} {m' l' : υ ⟶ ρ'}
    (hl' : S.Moves a b t' m' l') {R R' : Type u} [CommRing R] [Algebra k R] [CommRing R']
    [Algebra k R'] (e : P.p.obj ρ ≃ₐ[k] R) (e' : P.p.obj ρ' ≃ₐ[k] R') (φ : R →ₐ[k] R')
    (hm : ∀ c, e' ((P.p.map m').hom c) = φ (e ((P.p.map m).hom c)))
    (ht : ∀ x, e' (t' x) = φ (e (t x))) (c : P.p.obj υ) :
    e' ((P.p.map l').hom c) = φ (e ((P.p.map l).hom c)) := by
  obtain ⟨χ, hχ, hmχ⟩ := P.exists_comp_eq m m' e e' φ hm
  have ht' : ((P.p.map χ).hom : _ →* _).comp t = t' :=
    MonoidHom.ext fun x => e'.injective ((hχ _).trans (ht x).symm)
  have hlχ : l ≫ χ = l' := by
    refine (h t' m').unique ⟨?_, ?_⟩ hl'
    · rw [← Category.assoc, hl.left, S.move_comp, ht', Category.assoc, hmχ]
    · rw [K.map_comp, types_comp_apply, hl.right, ← types_comp_apply (K.map m), ← K.map_comp, hmχ]
  rw [← hlχ, P.p.map_comp]
  exact hχ _

include h in
/-- The action on a point of the spectrum, computed on any point over it. -/
theorem exists_act {R : Type u} [CommRing R] [Algebra k R] (t : Multiplicative Λ →* R)
    (g : P.p.obj υ →ₐ[k] R) : ∃ g' : P.p.obj υ →ₐ[k] R, ∀ ⦃ρ : P.obj⦄ (e : P.p.obj ρ ≃ₐ[k] R)
      ⦃s : Multiplicative Λ →* P.p.obj ρ⦄ ⦃m l : υ ⟶ ρ⦄, (∀ c, e ((P.p.map m).hom c) = g c) →
        (∀ x, e (s x) = t x) → S.Moves a b s m l → ∀ c, e ((P.p.map l).hom c) = g' c := by
  obtain ⟨ρ, e, m, hm⟩ := P.exists_lift_equiv υ g
  obtain ⟨l, hl, -⟩ := h ((e.symm : _ →* _).comp t) m
  refine ⟨e.toAlgHom.comp (P.p.map l).hom, fun ρ' e' s m' l' hm' hs hl' => ?_⟩
  exact hl.map_eq S h hl' e e' (AlgHom.id k R) (fun c => (hm' c).trans (hm c).symm)
    fun x => (hs x).trans (e.apply_symm_apply _).symm

/-- **The action on the spectrum** of the algebra of `υ`. -/
def action : TorusAction k (P.p.obj υ) Λ where
  act t g := (S.exists_act h t g).choose
  comp_act {R R'} _ _ _ _ φ t g := by
    obtain ⟨ρ, e, m, hm⟩ := P.exists_lift_equiv υ g
    obtain ⟨ρ', e', m', hm'⟩ := P.exists_lift_equiv υ (φ.comp g)
    obtain ⟨l, hl, -⟩ := h ((e.symm : _ →* _).comp t) m
    obtain ⟨l', hl', -⟩ := h ((e'.symm : _ →* _).comp ((φ : R →* R').comp t)) m'
    refine AlgHom.ext fun c => ?_
    refine Eq.trans ?_ ((S.exists_act h ((φ : R →* R').comp t) (φ.comp g)).choose_spec e' hm'
      (fun x => e'.apply_symm_apply _) hl' c)
    refine (congrArg φ ((S.exists_act h t g).choose_spec e hm (fun x => e.apply_symm_apply _)
      hl c)).symm.trans (hl.map_eq S h hl' e e' φ (fun c => ?_) (fun x => ?_) c).symm
    · exact (hm' c).trans (congrArg φ (hm c)).symm
    · exact (e'.apply_symm_apply _).trans (congrArg φ (e.apply_symm_apply _)).symm
  one_act g := by
    obtain ⟨ρ, e, m, hm⟩ := P.exists_lift_equiv υ g
    refine AlgHom.ext fun c => ?_
    exact ((S.exists_act h 1 g).choose_spec e (s := 1) hm (fun x => map_one e)
      ⟨(S.one_move _).symm, rfl⟩ c).symm.trans (hm c)
  mul_act t t' g := by
    obtain ⟨ρ, e, m, hm⟩ := P.exists_lift_equiv υ g
    have he (t : Multiplicative Λ →* _) (x) : e ((e.symm : _ →* _).comp t x) = t x :=
      e.apply_symm_apply _
    obtain ⟨l, hl, -⟩ := h ((e.symm : _ →* _).comp t') m
    obtain ⟨l', hl', -⟩ := h ((e.symm : _ →* _).comp t) l
    refine AlgHom.ext fun c => ?_
    refine ((S.exists_act h (t * t') g).choose_spec e hm (he _) ⟨?_, hl'.right.trans hl.right⟩
      c).symm.trans ((S.exists_act h t _).choose_spec e
        ((S.exists_act h t' g).choose_spec e hm (he _) hl) (he _) hl' c)
    rw [hl'.left, hl.left, ← S.mul_move]
    congr 1
    exact MonoidHom.ext fun x => (map_mul e.symm _ _).symm

/-- The action, computed on any point over a point of the spectrum. -/
theorem Moves.action_act {ρ : P.obj} {s : Multiplicative Λ →* P.p.obj ρ} {m l : υ ⟶ ρ}
    (hl : S.Moves a b s m l) {R : Type u} [CommRing R] [Algebra k R] (e : P.p.obj ρ ≃ₐ[k] R)
    {t : Multiplicative Λ →* R} {g : P.p.obj υ →ₐ[k] R} (hm : ∀ c, e ((P.p.map m).hom c) = g c)
    (ht : ∀ x, e (s x) = t x) (c : P.p.obj υ) :
    (S.action h).act t g c = e ((P.p.map l).hom c) :=
  ((S.exists_act h t g).choose_spec e hm ht hl c).symm

/-- Functions are invariant if they have the same values at all maps that the torus moves to each
other. -/
theorem mem_invariants {c : P.p.obj υ} (hc : ∀ ⦃ρ : P.obj⦄ ⦃s : Multiplicative Λ →* P.p.obj ρ⦄
    ⦃m l : υ ⟶ ρ⦄, S.Moves a b s m l → (P.p.map l).hom c = (P.p.map m).hom c) :
    c ∈ (S.action h).invariants := by
  refine TorusAction.mem_invariants _ |>.2 fun t g => ?_
  obtain ⟨ρ, e, m, hm⟩ := P.exists_lift_equiv υ g
  obtain ⟨l, hl, -⟩ := h ((e.symm : _ →* _).comp t) m
  rw [hl.action_act S h e hm (fun _ => e.apply_symm_apply _), hc hl, hm]

end MapAction

/-- **The invariant functions are finite** over an algebra `B` of invariant functions if maps over
`k⸨X⸩` over arcs of `B` extend over `k⟦X⟧` up to the action. -/
theorem MapAction.finite_invariants {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {P : ClassicalPrestack k} {A : P.obj} {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ]
    [Module.Finite ℤ Λ] (S : MapAction P A Λ) {K : P.obj ⥤ Type w} {υ : P.obj} {a : A ⟶ υ}
    {b : K.obj υ} (h : ∀ ⦃ρ : P.obj⦄ (t : Multiplicative Λ →* P.p.obj ρ) (m : υ ⟶ ρ),
      ∃! l, S.Moves a b t m l) {B : Type u} [CommRing B] [Algebra k B] [Algebra.FiniteType k B]
    [Algebra.FiniteType k (P.p.obj υ)] (π : B →ₐ[k] P.p.obj υ)
    (hπ : ∀ c, π c ∈ (S.action h).invariants)
    (hext : ∀ ⦃ρ : P.obj⦄ (e : P.p.obj ρ ≃ₐ[k] k⸨X⸩) (m : υ ⟶ ρ) (f : B →ₐ[k] k⟦X⟧),
      (∀ c, e ((P.p.map m).hom (π c)) = algebraMap k⟦X⟧ k⸨X⸩ (f c)) →
        ∃ (τ : P.obj) (e' : P.p.obj τ ≃ₐ[k] k⟦X⟧) (n : τ ⟶ ρ) (t : _) (j : υ ⟶ τ),
          (∀ x, e ((P.p.map n).hom x) = algebraMap k⟦X⟧ k⸨X⸩ (e' x)) ∧
            S.Moves a b t m (j ≫ n)) :
    (π.codRestrict (S.action h).invariants hπ).Finite := by
  refine (S.action h).finite_invariants_of_arcs _ _ fun f g hfg => ?_
  obtain ⟨ρ, e, m, hm⟩ := P.exists_lift_equiv υ g
  obtain ⟨τ, e', n, t, j, hn, hj⟩ := hext e m f fun c => (hm _).trans (hfg c)
  refine ⟨(e : _ →* _).comp t, fun c => ⟨e' ((P.p.map j).hom c), ?_⟩⟩
  rw [hj.action_act S h e hm (fun _ => rfl) c, P.p.map_comp]
  exact (hn _).symm

end MainEquivalence
