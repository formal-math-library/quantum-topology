/-
Tests for points whose maps are a torsor under a finite group.
-/
import Canon.DerivedGeometry.QuotientPrestack
import Canon.MainEquivalence.TorsorPoint
import Mathlib.RingTheory.Etale.Pi
import Mathlib.RingTheory.RootsOfUnity.Basic

/-!
# Tests for `SatakeTheory.MainEquivalence.IsTorsorPoint`

Example.  Over a ring in which two is invertible the trivial torsor under `μ₂` is a torsor point of
the classifying prestack of `μ₂` under the group of signs: the square roots of one of a ring are
signs on the parts of a decomposition.

Non-example.  The zero ring has no map to any other ring.  Under every group it is a pseudo-torsor
point of the prestack of algebras, and it is no torsor point.

Property.  Over a nonzero ring without idempotents but zero and one the group permutes the maps out
of a pseudo-torsor point simply transitively.
-/

namespace TorsorPointSanity

noncomputable section

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.ClassicalPrestack Opposite ComplementaryLemmas
  SatakeTheory.MainEquivalence

/-- The square roots of one. -/
def muTwo (k : Type u) [CommRing k] : CommAlgCat.{u} k ⥤ GrpCat.{u} where
  obj R := GrpCat.of (rootsOfUnity 2 R)
  map f := GrpCat.ofHom (restrictRootsOfUnity f.hom 2)
  map_id _ := rfl
  map_comp _ _ := rfl

variable (k : Type u) [CommRing k]

/-- A sign, as a square root of one. -/
def signRoot (R : CommAlgCat.{u} k) : ℤˣ →* (muTwo k).obj R where
  toFun z := (⟨Units.map (Int.castRingHom R).toMonoidHom z, by
    rw [mem_rootsOfUnity, ← map_pow, Int.units_sq, map_one]⟩ : rootsOfUnity 2 R)
  map_one' := Subtype.ext (map_one _)
  map_mul' a b := Subtype.ext (map_mul _ a b)

variable {k} in
theorem map_signRoot {R S : CommAlgCat.{u} k} (f : R ⟶ S) (z : ℤˣ) :
    (muTwo k).map f (signRoot k R z) = signRoot k S z :=
  Subtype.ext (Units.ext (map_intCast f.hom (z : ℤ)))

/-- Signs move the points of the classifying prestack of `μ₂`. -/
def signs : ℤˣ →* (classifying (muTwo k)).baseCenter where
  toFun z := ⟨{
    app P := (⟨𝟙 _, signRoot k P.base z, rfl⟩ : ActedFunctor.QuotientPoint.Hom P P)
    naturality P Q f := by
      refine ActedFunctor.QuotientPoint.Hom.ext
        ((Category.comp_id _).trans (Category.id_comp _).symm) ?_
      change signRoot k Q.base z * (muTwo k).map (𝟙 _) f.elem =
        f.elem * (muTwo k).map f.base (signRoot k P.base z)
      rw [map_signRoot, CategoryTheory.Functor.map_id]
      exact mul_comm (G := rootsOfUnity 2 Q.base) _ _ }, fun _ => rfl⟩
  map_one' := Subtype.ext (CatCenter.ext _ _ fun P =>
    ActedFunctor.QuotientPoint.Hom.ext rfl (map_one (signRoot k P.base)))
  map_mul' a b := Subtype.ext (CatCenter.ext _ _ fun P =>
    ActedFunctor.QuotientPoint.Hom.ext (Category.comp_id _).symm (by
      change signRoot k P.base (a * b) =
        signRoot k P.base a * (muTwo k).map (𝟙 _) (signRoot k P.base b)
      rw [CategoryTheory.Functor.map_id]
      exact map_mul (signRoot k P.base) a b))

/-- The trivial torsor over the ground ring. -/
def trivialPoint : (classifying (muTwo k)).obj :=
  (⟨CommAlgCat.of k k, PUnit.unit⟩ : ActedFunctor.QuotientPoint (ActedFunctor.point _))

/-- A square root of one is one on a clopen part and minus one on the rest. -/
theorem exists_idempotent [Invertible (2 : k)] {R : Type u} [CommRing R] [Algebra k R] {v : R}
    (hv : v * v = 1) : ∃ e : R, IsIdempotentElem e ∧ e + e = 1 + v := by
  have h (s : R) : (⅟2 : k) • (s + s) = s := by
    rw [← two_smul k s, smul_smul, invOf_mul_self, one_smul]
  refine ⟨(⅟2 : k) • (1 + v), ?_, (smul_add _ _ _).symm.trans (h _)⟩
  rw [IsIdempotentElem, smul_mul_smul_comm, show (1 + v) * (1 + v) = (1 + v) + (1 + v) by
    linear_combination hv, mul_smul, h]

/-- Maps out of two copies of an algebra are maps out of it with a square root of one. -/
theorem existsUnique_algHom [Invertible (2 : k)] {R S : Type u} [CommRing R] [CommRing S]
    [Algebra k R] [Algebra k S] (f : R →ₐ[k] S) {v : S} (hv : v * v = 1) :
    ∃! g : (Bool → R) →ₐ[k] S, (∀ r, g (fun _ => r) = f r) ∧ g (fun b => cond b 1 (-1)) = v := by
  obtain ⟨e, hee, he⟩ := exists_idempotent k hv
  refine ⟨{ toFun h := f (h true) * e + f (h false) * (1 - e)
            map_one' := by simp
            map_zero' := by simp
            map_mul' h h' := by
              simp only [Pi.mul_apply, map_mul]
              linear_combination (f (h true) - f (h false)) * (f (h' false) - f (h' true)) * hee.eq
            map_add' h h' := by
              simp only [Pi.add_apply, map_add]
              ring
            commutes' r := by
              simp
              ring }, ⟨fun r => ?_, ?_⟩, fun g hg => ?_⟩
  · change f r * e + f r * (1 - e) = f r
    ring
  · change f 1 * e + f (-1) * (1 - e) = v
    rw [map_neg, map_one]
    linear_combination he
  · have h2 : IsUnit (2 : S) := by
      rw [← map_ofNat (algebraMap k S) 2]
      exact (isUnit_of_invertible (2 : k)).map (algebraMap k S)
    have hd : g (fun b => cond b 1 0) = e := h2.mul_left_cancel (by
      rw [two_mul, two_mul, he, ← map_add, ← hg.2, ← map_one g, ← map_add]
      exact congrArg g (by funext b; cases b <;> simp))
    refine AlgHom.ext fun h => ?_
    have hh : h = (fun _ => h true) * (fun b => cond b 1 0) +
        (fun _ => h false) * (1 - fun b => cond b 1 0) := by
      funext b
      cases b <;> simp
    have := congrArg g hh
    rwa [map_add, map_mul, map_mul, hg.1, hg.1, map_sub, map_one, hd] at this

/-- **A torsor point**: the trivial torsor over the ground ring, if two is invertible. -/
theorem isTorsorPoint_trivialPoint [Invertible (2 : k)] :
    IsTorsorPoint (signs k) (trivialPoint k) where
  isLocallyReached (x : ActedFunctor.QuotientPoint _) q := by
    let e : trivialPoint k ⟶ x :=
      (⟨CommAlgCat.ofHom (Algebra.ofId _ _), 1, rfl⟩ : ActedFunctor.QuotientPoint.Hom _ _)
    exact ⟨x, 𝟙 _, RingHom.Smooth.id _, ⟨q, rfl⟩, (), ⟨e⟩⟩
  hasSmoothElements (x : ActedFunctor.QuotientPoint _) := by
    let f : x.base →ₐ[k] (Bool → x.base) := IsScalarTower.toAlgHom k x.base (Bool → x.base)
    let b : ActedFunctor.QuotientPoint (ActedFunctor.point (muTwo k)) :=
      ⟨CommAlgCat.of k (Bool → x.base), PUnit.unit⟩
    let u : rootsOfUnity 2 (Bool → x.base) :=
      rootsOfUnity.mkOfPowEq (fun b => cond b 1 (-1)) (by funext b; cases b <;> simp)
    let m : x ⟶ b := (⟨CommAlgCat.ofHom f, 1, rfl⟩ : ActedFunctor.QuotientPoint.Hom _ _)
    let e : trivialPoint k ⟶ b :=
      (⟨CommAlgCat.ofHom (Algebra.ofId _ _), u, rfl⟩ : ActedFunctor.QuotientPoint.Hom _ _)
    refine ⟨b, m, e, ?_, fun {c} g y => ?_⟩
    · exact (RingHom.smooth_algebraMap (R := x.base) (S := Bool → x.base)).2 inferInstance
    · change ActedFunctor.QuotientPoint (ActedFunctor.point (muTwo k)) at c
      change ActedFunctor.QuotientPoint.Hom x c at g
      change ActedFunctor.QuotientPoint.Hom (trivialPoint k) c at y
      let v : rootsOfUnity 2 c.base := (g.elem⁻¹ * y.elem : (muTwo k).obj c.base)
      let w : c.base := (v : c.baseˣ)
      obtain ⟨h, ⟨h₁, h₂⟩, hu⟩ := existsUnique_algHom k g.base.hom (v := w)
        ((sq w).symm.trans (congrArg Units.val ((mem_rootsOfUnity 2 _).1 v.2)))
      have hm (h' : ActedFunctor.QuotientPoint.Hom b c) :
          m ≫ (show b ⟶ c from h') = g ↔
            (∀ r, h'.base.hom (fun _ => r) = g.base.hom r) ∧ h'.elem = g.elem := by
        have e₁ : (m ≫ (show b ⟶ c from h') : ActedFunctor.QuotientPoint.Hom x c).elem =
            h'.elem := by
          change h'.elem * (muTwo k).map _ 1 = _
          rw [map_one, mul_one]
        refine ⟨fun e => ⟨fun r => ?_,
          e₁.symm.trans (congrArg ActedFunctor.QuotientPoint.Hom.elem e)⟩,
          fun e => ActedFunctor.QuotientPoint.Hom.ext (CommAlgCat.hom_ext (AlgHom.ext e.1))
            (e₁.trans e.2)⟩
        exact congrArg (fun q : ActedFunctor.QuotientPoint.Hom x c => q.base.hom r) e
      have he (h' : ActedFunctor.QuotientPoint.Hom b c) (hg : h'.elem = g.elem) :
          e ≫ (show b ⟶ c from h') = y ↔ h'.base.hom (fun b => cond b 1 (-1)) = w := by
        have e₁ : (muTwo k).map h'.base u = v ↔ h'.base.hom (fun b => cond b 1 (-1)) = w :=
          ⟨fun e => congrArg (fun q : rootsOfUnity 2 c.base => ((q : c.baseˣ) : c.base)) e,
            fun e => Subtype.ext (Units.ext e)⟩
        rw [← e₁]
        refine ⟨fun e => ?_, fun e => ActedFunctor.QuotientPoint.Hom.ext
          (CommAlgCat.hom_ext (Subsingleton.elim (α := k →ₐ[k] c.base) _ _)) ?_⟩
        · have := congrArg ActedFunctor.QuotientPoint.Hom.elem e
          change h'.elem * (muTwo k).map h'.base u = y.elem at this
          change _ = g.elem⁻¹ * y.elem
          rw [← this, hg, inv_mul_cancel_left]
        · change h'.elem * (muTwo k).map h'.base u = y.elem
          rw [e, hg]
          exact mul_inv_cancel_left g.elem y.elem
      refine ⟨(⟨CommAlgCat.ofHom h, g.elem, rfl⟩ : ActedFunctor.QuotientPoint.Hom b c),
        ⟨(hm _).2 ⟨h₁, rfl⟩, (he _ rfl).2 h₂⟩, fun h' hh => ?_⟩
      have h₃ := (hm h').1 hh.1
      exact ActedFunctor.QuotientPoint.Hom.ext
        (CommAlgCat.hom_ext (hu _ ⟨h₃.1, (he h' h₃.2).1 hh.2⟩)) h₃.2
  eq_one {x} hx g z h := by
    have h' : signRoot k x.base z * (muTwo k).map (𝟙 _) g.elem = g.elem :=
      congrArg ActedFunctor.QuotientPoint.Hom.elem h
    rw [CategoryTheory.Functor.map_id] at h'
    have h₁ : ((z : ℤ) : x.base) = 1 := congrArg
      (fun y : rootsOfUnity 2 x.base => ((y : x.baseˣ) : x.base)) (mul_eq_right.1 h')
    rcases Int.units_eq_one_or z with rfl | rfl
    · rfl
    · have h₂ : algebraMap k x.base 2 = 0 := by
        rw [map_ofNat]
        push_cast at h₁
        linear_combination -h₁
      have : Nontrivial x.base := hx
      exact (((isUnit_of_invertible (2 : k)).map (algebraMap k x.base)).ne_zero h₂).elim
  exists_idempotents {x} g g' := by
    change ActedFunctor.QuotientPoint (ActedFunctor.point (muTwo k)) at x
    change ActedFunctor.QuotientPoint.Hom (trivialPoint k) x at g g'
    let v : rootsOfUnity 2 x.base := (g.elem⁻¹ * g'.elem : (muTwo k).obj x.base)
    obtain ⟨e, he, hv⟩ := exists_idempotent k (v := ((v : x.baseˣ) : x.base)) (by
      rw [← sq]
      exact congrArg Units.val ((mem_rootsOfUnity 2 _).1 v.2))
    refine ⟨2, (![e, (1 : x.base) - e] : Fin 2 → x.base), ![1, -1],
      CompleteOrthogonalIdempotents.of_isIdempotentElem he, fun i {y} φ hφ => ?_⟩
    change ActedFunctor.QuotientPoint (ActedFunctor.point (muTwo k)) at y
    change ActedFunctor.QuotientPoint.Hom x y at φ
    have hz : (muTwo k).map φ.base v = signRoot k y.base ((![1, -1] : Fin 2 → ℤˣ) i) := by
      refine Subtype.ext (Units.ext ?_)
      change φ.base.hom ((v : x.baseˣ) : x.base) = (((![1, -1] : Fin 2 → ℤˣ) i : ℤ) : y.base)
      have := congrArg φ.base.hom hv
      rw [map_add, map_add, map_one] at this
      change φ.base.hom _ = 1 at hφ
      fin_cases i
      · change φ.base.hom e = 1 at hφ
        simp
        linear_combination 2 * hφ - this
      · change φ.base.hom (1 - e) = 1 at hφ
        rw [map_sub, map_one] at hφ
        simp
        linear_combination - 2 * hφ - this
    refine ActedFunctor.QuotientPoint.Hom.ext
      (CommAlgCat.hom_ext (Subsingleton.elim (α := k →ₐ[k] y.base) _ _)) ?_
    change φ.elem * (muTwo k).map φ.base g'.elem = (signRoot k y.base ((![1, -1] : Fin 2 → ℤˣ) i) *
      (muTwo k).map (𝟙 _) φ.elem) * (muTwo k).map (φ.base ≫ 𝟙 _) g.elem
    rw [← hz, CategoryTheory.Functor.map_id, Category.comp_id]
    change _ = ((muTwo k).map φ.base (g.elem⁻¹ * g'.elem) * φ.elem) * _
    rw [map_mul, map_inv]
    let φe : rootsOfUnity 2 y.base := φ.elem
    let ge : rootsOfUnity 2 y.base := (muTwo k).map φ.base g.elem
    let ge' : rootsOfUnity 2 y.base := (muTwo k).map φ.base g'.elem
    change φe * ge' = ge⁻¹ * ge' * φe * ge
    rw [mul_right_comm _ φe ge, mul_right_comm _ ge' ge, inv_mul_cancel, one_mul, mul_comm]

/-- The zero ring, as an algebra. -/
def zeroPoint : (base k).obj :=
  (CommAlgCat.of k PUnit.{u + 1} : CommAlgCat.{u} k)

variable {k} in
/-- Only zero rings receive a map from the zero ring. -/
theorem not_nontrivial_of_zeroPoint {x : (base k).obj} (g : zeroPoint k ⟶ x) :
    ¬ Nontrivial ((base k).p.obj x) := by
  let f : PUnit.{u + 1} →ₐ[k] (base k).p.obj x := ((base k).p.map g).hom
  exact fun h => zero_ne_one (((map_zero f).symm.trans (congrArg f rfl)).trans (map_one f))

/-- **A pseudo-torsor point**: the zero ring, under every group. -/
theorem isPseudoTorsorPoint_zeroPoint (Γ : Type*) [Group Γ] :
    IsPseudoTorsorPoint (1 : Γ →* (base k).baseCenter) (zeroPoint k) := by
  refine ⟨fun (x : CommAlgCat.{u} k) => ?_, fun hx g => (not_nontrivial_of_zeroPoint g hx).elim,
    fun {x} g g' => ⟨0, Fin.elim0, Fin.elim0, ⟨⟨fun i => i.elim0, fun i => i.elim0⟩, ?_⟩,
      fun i => i.elim0⟩⟩
  · let m : x →ₐ[k] PUnit.{u + 1} :=
      { toFun _ := PUnit.unit, map_one' := rfl, map_mul' _ _ := rfl, map_zero' := rfl,
        map_add' _ _ := rfl, commutes' _ := rfl }
    refine ⟨zeroPoint k, CommAlgCat.ofHom m, 𝟙 (zeroPoint k), ?_, fun {c} f y =>
      ⟨y, ⟨?_, (Category.id_comp y :)⟩, fun g hg => (Category.id_comp g).symm.trans hg.2⟩⟩
    · exact (RingHom.smooth_algebraMap (R := x) (S := PUnit.{u + 1})).2 inferInstance
    · have : Subsingleton ((base k).p.obj c) := not_nontrivial_iff_subsingleton.1
        (not_nontrivial_of_zeroPoint y)
      exact CommAlgCat.hom_ext (B := (base k).p.obj c) (AlgHom.ext fun _ => this.elim _ _)
  · exact (not_nontrivial_iff_subsingleton.1 (not_nontrivial_of_zeroPoint g)).elim _ _

/-- **It is no torsor point**: no other ring receives a map from it. -/
theorem not_isTorsorPoint_zeroPoint [Nontrivial k] (Γ : Type*) [Group Γ] :
    ¬ IsTorsorPoint (1 : Γ →* (base k).baseCenter) (zeroPoint k) := by
  intro h
  obtain ⟨q⟩ : Nonempty (PrimeSpectrum k) := inferInstance
  obtain ⟨c, m, -, ⟨r, -⟩, _, ⟨g⟩⟩ := h.isLocallyReached (CommAlgCat.of k k : CommAlgCat.{u} k) q
  exact not_nontrivial_of_zeroPoint g r.nontrivial

/-- **Simply transitive**: over a ring with two idempotents any two maps out of a pseudo-torsor
point differ by one element of the group. -/
theorem existsUnique_eq_comp {k : Type u} [CommRing k] {X : ClassicalPrestack k} {Γ : Type*}
    [Group Γ] {ρ : Γ →* X.baseCenter} {a x : X.obj} (h : IsPseudoTorsorPoint ρ a)
    (hx : Nontrivial (X.p.obj x)) (hi : ∀ e : X.p.obj x, IsIdempotentElem e → e = 0 ∨ e = 1)
    (g g' : a ⟶ x) : ∃! z : Γ, g' = g ≫ (ρ z).1.app x := by
  obtain ⟨n, e, z, he, hz⟩ := h.exists_idempotents g g'
  obtain ⟨i, h₁⟩ : ∃ i, e i = 1 := by
    by_contra! h₀
    exact zero_ne_one ((Finset.sum_eq_zero fun i _ =>
      (hi _ (he.idem i)).resolve_right (h₀ i)).symm.trans he.complete)
  have hg : g' = g ≫ (ρ (z i)).1.app x := by
    have := hz i (𝟙 x) (by rw [X.p.map_id, h₁]; rfl)
    rwa [Category.comp_id, Category.id_comp] at this
  have hmul (v w : Γ) : (ρ (v * w)).1.app x = (ρ w).1.app x ≫ (ρ v).1.app x := by
    rw [map_mul]
    rfl
  have hv {v : Γ} (hv : g' = g ≫ (ρ v).1.app x) : g' ≫ (ρ v⁻¹).1.app x = g := by
    rw [hv, Category.assoc, ← hmul, inv_mul_cancel, map_one]
    exact Category.comp_id g
  refine ⟨z i, hg, fun w hw => (mul_inv_eq_one.1 (h.eq_one hx g' ?_)).symm⟩
  rw [hmul, ← Category.assoc, hv hw, ← hg]

end

end TorsorPointSanity
