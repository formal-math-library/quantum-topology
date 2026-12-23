import Canon.LanglandsStatement.SatakeFunctor.RootSet
import Canon.Lemmas.LanglandsSpectral.HK.CrossFactor
import Canon.Lemmas.LanglandsSpectral.HK.GlobalChainPush
import Mathlib.Dynamics.Newton

/-!
# Natural units at chains of modifications with a point of affine space

A unit of a polynomial ring over a domain is a constant.  So units that are natural in a map from a
chain on the curve to one on discs and in a point of affine space do not depend on the point up to
nilpotents.  If they are one at the point zero, then they have natural square roots.

## Main results

* `MainEquivalence.isNilpotent_sub_of_natural`: the units of an algebra and its extensions.
* `MainEquivalence.exists_root_of_isNilpotent`: the roots of units that are one up to nilpotents.
* `MainEquivalence.isNilpotent_unit_sub`, `MainEquivalence.exists_unit_root`: those at chains.
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement LanglandsSpectral
open InfinityCat (Operation)

namespace MainEquivalence

/-- Natural units at points of affine space do not depend on the point up to nilpotents. -/
theorem isNilpotent_sub_of_natural {k : Type u} [CommRing k] {R : CommAlgCat.{u} k} {ι : Type*}
    {v : ∀ {S : CommAlgCat.{u} k}, (R ⟶ S) → (ι → S) → Sˣ}
    (hv : ∀ {S S' : CommAlgCat.{u} k} (φ : R ⟶ S) (g : S ⟶ S') (z : ι → S),
      g.hom (v φ z : S) = v (φ ≫ g) fun i => g.hom (z i)) (z z' : ι → R) :
    IsNilpotent ((v (𝟙 R) z : R) - v (𝟙 R) z') := by
  refine mem_nilradical.1 ?_
  rw [nilradical_eq_sInf]
  refine Ideal.mem_sInf.2 fun {p} hp => ?_
  have : p.IsPrime := hp
  let q : R ⟶ CommAlgCat.of k (R ⧸ p) := CommAlgCat.ofHom (Ideal.Quotient.mkₐ k p)
  let c : CommAlgCat.of k (R ⧸ p) ⟶ CommAlgCat.of k (Polynomial (R ⧸ p)) :=
    CommAlgCat.ofHom ((Polynomial.CAlgHom (R := k) (A := R ⧸ p)))
  let l (i : ι) : Polynomial (R ⧸ p) :=
    Polynomial.C (q.hom (z i)) + Polynomial.X * Polynomial.C (q.hom (z' i) - q.hom (z i))
  obtain ⟨r, -, hr⟩ := Polynomial.isUnit_iff.1 (v (q ≫ c) l).isUnit
  have key (a : R ⧸ p) (y : ι → R)
      (hy : ∀ i, q.hom (z i) + a * (q.hom (z' i) - q.hom (z i)) = q.hom (y i)) :
      q.hom (v (𝟙 R) y : R) = r := by
    let e : CommAlgCat.of k (Polynomial (R ⧸ p)) ⟶ CommAlgCat.of k (R ⧸ p) :=
      CommAlgCat.ofHom ((Polynomial.aeval a).restrictScalars k)
    have he : c ≫ e = 𝟙 _ := CommAlgCat.hom_ext (AlgHom.ext fun x => Polynomial.aeval_C a x)
    have h := hv (q ≫ c) e l
    rw [Category.assoc, he, Category.comp_id, ← hr] at h
    have h' := hv (𝟙 R) q y
    rw [Category.id_comp] at h'
    refine h'.trans (Eq.trans ?_ (h.symm.trans (Polynomial.aeval_C a r)))
    refine congrArg (fun w => (v q w : R ⧸ p)) (funext fun i => (hy i).symm.trans ?_)
    simp [l, e]
  refine Ideal.Quotient.eq.1 ((key 0 z fun i => ?_).trans (key 1 z' fun i => ?_).symm)
  · rw [zero_mul, add_zero]
  · rw [one_mul, add_sub_cancel]

open Polynomial in
/-- An element that is one up to nilpotents has one such square root. -/
theorem existsUnique_sq_eq_of_isNilpotent {R : Type*} [CommRing R] (h₂ : IsUnit (2 : R)) {a : R}
    (ha : IsNilpotent (1 - a)) : ∃! s : R, IsNilpotent (1 - s) ∧ s ^ 2 = a := by
  have h := existsUnique_nilpotent_sub_and_aeval_eq_zero (R := R) (P := X ^ 2 - C a) (x := (1 : R))
    (by simpa using ha) (by simpa [derivative_X_pow, one_add_one_eq_two] using h₂)
  simpa [sub_eq_zero] using h

/-- Products of elements that are one up to nilpotents are. -/
theorem isNilpotent_one_sub_mul {R : Type*} [CommRing R] {a b : R} (ha : IsNilpotent (1 - a))
    (hb : IsNilpotent (1 - b)) : IsNilpotent (1 - a * b) := by
  rw [show 1 - a * b = (1 - a) + a * (1 - b) by ring]
  exact (Commute.all _ _).isNilpotent_add ha ((Commute.all _ _).isNilpotent_mul_left hb)

/-- **Units that are one up to nilpotents have natural square roots.** -/
theorem exists_root_of_isNilpotent (k : Type u) [Field k] [CharZero k] :
    ∃ r : ∀ {R : Type u} [CommRing R] [Algebra k R], Rˣ → Rˣ,
      ∀ {R : Type u} [CommRing R] [Algebra k R] (a : Rˣ), IsNilpotent (1 - (a : R)) →
        r a ^ 2 = a ∧ (∀ b : Rˣ, IsNilpotent (1 - (b : R)) → r (a * b) = r a * r b) ∧
          ∀ {S : Type u} [CommRing S] [Algebra k S] (g : R →ₐ[k] S) (b : Sˣ), g a = b →
            g (r a : R) = r b := by
  have h₂ (R : Type u) [CommRing R] [Algebra k R] : IsUnit (2 : R) := by
    simpa only [map_ofNat] using (IsUnit.mk0 (2 : k) two_ne_zero).map (algebraMap k R)
  have key (R : Type u) [CommRing R] [Algebra k R] (a : Rˣ) :
      ∃ s : Rˣ, IsNilpotent (1 - (a : R)) → IsNilpotent (1 - (s : R)) ∧ (s : R) ^ 2 = a := by
    by_cases ha : IsNilpotent (1 - (a : R))
    · obtain ⟨s, hs, -⟩ := existsUnique_sq_eq_of_isNilpotent (h₂ R) ha
      exact ⟨((isUnit_pow_iff two_ne_zero).1 (hs.2 ▸ a.isUnit)).unit, fun _ => hs⟩
    · exact ⟨1, fun h => (ha h).elim⟩
  choose r hr using key
  refine ⟨fun {R} _ _ => r R, fun {R} _ _ a ha =>
    ⟨Units.ext (hr R a ha).2, fun b hb => Units.ext ?_, fun {S} _ _ g b e => ?_⟩⟩
  · have hab := isNilpotent_one_sub_mul ha hb
    refine (existsUnique_sq_eq_of_isNilpotent (h₂ R) hab).unique (hr R (a * b) hab)
      ⟨isNilpotent_one_sub_mul (hr R a ha).1 (hr R b hb).1, ?_⟩
    exact (mul_pow _ _ 2).trans (congrArg₂ _ (hr R a ha).2 (hr R b hb).2)
  · have hb : IsNilpotent (1 - (b : S)) := by simpa [e] using ha.map g
    refine (existsUnique_sq_eq_of_isNilpotent (h₂ S) hb).unique
      ⟨by simpa using (hr R a ha).1.map g, ?_⟩ (hr S b hb)
    rw [← map_pow, (hr R a ha).2, e]

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {G : Over (Spec (CommRingCat.of k))} [GrpObj G] {ι : Type*}

/-- The base change of a chain on the curve along a map to discs. -/
abbrev extendedChain {A : GlobalChain.{u, w} X G} {B : ColourChain.{u, w} X G} (f : CrossChain A B)
    {S : CommAlgCat.{u} k} (φ : B.chain.algebra ⟶ S) : GlobalChain.{u, w} X G :=
  GlobalChain.push A (𝟙 A.operation) (f.map ≫ φ)

/-- The base change of a map to discs. -/
abbrev extendedCross {A : GlobalChain.{u, w} X G} {B : ColourChain.{u, w} X G} (f : CrossChain A B)
    {S : CommAlgCat.{u} k} (φ : B.chain.algebra ⟶ S) :
    CrossChain (extendedChain f φ) (CrossChain.restrictChain (extendedChain f φ) f.operation
      (𝟙 S)) :=
  CrossChain.toRestrict (extendedChain f φ) f.operation (𝟙 S)

/-- A map to discs maps to its base changes. -/
theorem exists_extendedCross {A : GlobalChain.{u, w} X G} {B : ColourChain.{u, w} X G}
    (f : CrossChain A B) {S : CommAlgCat.{u} k} (φ : B.chain.algebra ⟶ S) :
    ∃ (a : A ⟶ extendedChain f φ)
      (h : B ⟶ CrossChain.restrictChain (extendedChain f φ) f.operation (𝟙 S)),
      f.postcomp h = (extendedCross f φ).precomp a ∧ GlobalChain.Hom.map a = f.map ≫ φ ∧
        ColourChain.Hom.operation h = 𝟙 B.operation ∧
          ChainPoint.Hom.map (ColourChain.Hom.chain h) = φ := by
  obtain ⟨h, ⟨ho, hm, hc⟩, -⟩ := CrossChain.existsUnique_factor
    (C := CrossChain.restrictChain (extendedChain f φ) f.operation (𝟙 S)) (𝟙 B.operation) f
    ((extendedCross f φ).precomp (GlobalChain.toPush A (𝟙 A.operation) (f.map ≫ φ))) φ
    ((Category.comp_id (obj := Operation HeckeActionOperad.toFinPtd.{w}) f.operation).trans
      (Category.id_comp (obj := Operation HeckeActionOperad.toFinPtd.{w}) f.operation).symm)
    (Category.comp_id _).symm
  exact ⟨_, h, hc, rfl, ho, hm⟩

/-- The base changes of a map to discs are natural. -/
theorem exists_extendedCross_comp {A : GlobalChain.{u, w} X G} {B : ColourChain.{u, w} X G}
    (f : CrossChain A B) {S S' : CommAlgCat.{u} k} (φ : B.chain.algebra ⟶ S) (g : S ⟶ S') :
    ∃ (a : extendedChain f φ ⟶ extendedChain f (φ ≫ g))
      (h : CrossChain.restrictChain (extendedChain f φ) f.operation (𝟙 S) ⟶
        CrossChain.restrictChain (extendedChain f (φ ≫ g)) f.operation (𝟙 S')),
      (extendedCross f φ).postcomp h = (extendedCross f (φ ≫ g)).precomp a ∧
        GlobalChain.Hom.map a = g ∧ ColourChain.Hom.operation h = 𝟙 B.operation ∧
          ChainPoint.Hom.map (ColourChain.Hom.chain h) = g := by
  obtain ⟨a, ⟨ao, am, -⟩, -⟩ := GlobalChain.existsUnique_factor
    (GlobalChain.toPush A (𝟙 A.operation) (f.map ≫ φ))
    (GlobalChain.toPush A (𝟙 A.operation) (f.map ≫ φ ≫ g)) (𝟙 A.operation) g
    (Category.id_comp _) (Category.assoc _ _ _)
  obtain ⟨h, ⟨ho, hm, hc⟩, -⟩ := CrossChain.existsUnique_factor
    (B := CrossChain.restrictChain (extendedChain f φ) f.operation (𝟙 S))
    (C := CrossChain.restrictChain (extendedChain f (φ ≫ g)) f.operation (𝟙 S')) (𝟙 B.operation)
    (extendedCross f φ) ((extendedCross f (φ ≫ g)).precomp a) g
    ((Category.comp_id (obj := Operation HeckeActionOperad.toFinPtd.{w}) f.operation).trans
      ((congrArg f.operation.precomp ao).trans (Category.id_comp
        (obj := Operation HeckeActionOperad.toFinPtd.{w}) f.operation)).symm)
    ((Category.id_comp _).trans (am.symm.trans (Category.comp_id _).symm))
  exact ⟨a, h, hc, am, ho, hm⟩

/-- A run is the inverse image of its transport. -/
theorem isComap_eqToHom {ρ ρ' : FactorisationOperation.{w}} (e : ρ = ρ') (D : RootSet ρ) :
    RootSet.IsComap (eqToHom e) D (RootSet.comap (eqToHom e.symm) D) := by
  subst e
  exact (RootSet.isComap_id_iff.2 rfl).of_comp

omit [IsAlgClosed k] in
/-- A map over the identity of a part has its map of operations. -/
theorem operation_chain_eq_eqToHom {B C : ColourChain.{u, w} X G} (h : B ⟶ C)
    (e : B.operation = C.operation) (he : ColourChain.Hom.operation h = eqToHom e) :
    ChainPoint.Hom.operation (ColourChain.Hom.chain h) =
      eqToHom (B.operation_eq.trans ((congrArg _ e).trans C.operation_eq.symm)) := by
  have h' := ColourChain.Hom.operation_eq h
  rw [he, eqToHom_map] at h'
  rw [← cancel_epi (eqToHom B.operation_eq.symm), ← cancel_mono (eqToHom C.operation_eq),
    Category.assoc, h']
  simp

variable {v : ∀ {A : GlobalChain.{u, w} X G} {B : ColourChain.{u, w} X G}, CrossChain A B →
    RootSet B.chain.operation → (ι → A.algebra) → (B.chain.algebra)ˣ}

/-- **Natural units at chains with a point of affine space** do not depend on the point up to
nilpotents. -/
theorem isNilpotent_unit_sub
    (hv : ∀ {A A' : GlobalChain.{u, w} X G} {B B' : ColourChain.{u, w} X G} {f : CrossChain A B}
      {f' : CrossChain A' B'} {a : A ⟶ A'} {h : B ⟶ B'}, f.postcomp h = f'.precomp a →
        ∀ {D : RootSet B.chain.operation} {D' : RootSet B'.chain.operation},
          RootSet.IsComap (ChainPoint.Hom.operation (ColourChain.Hom.chain h)) D D' →
            ∀ z, (ChainPoint.Hom.map (ColourChain.Hom.chain h)).hom (v f D z : B.chain.algebra) =
              v f' D' fun i => (GlobalChain.Hom.map a).hom (z i))
    {A : GlobalChain.{u, w} X G} {B : ColourChain.{u, w} X G} (f : CrossChain A B)
    (D : RootSet B.chain.operation) (z z' : ι → A.algebra) :
    IsNilpotent ((v f D z : B.chain.algebra) - v f D z') := by
  let D₀ : RootSet (ColourOperation.toFactorisation.obj B.operation) :=
    RootSet.comap (eqToHom B.operation_eq.symm) D
  let V {S : CommAlgCat.{u} k} (φ : B.chain.algebra ⟶ S) (y : ι → S) : Sˣ :=
    v (extendedCross f φ) D₀ y
  have hV {S S' : CommAlgCat.{u} k} (φ : B.chain.algebra ⟶ S) (g : S ⟶ S') (y : ι → S) :
      g.hom (V φ y : S) = V (φ ≫ g) fun i => g.hom (y i) := by
    obtain ⟨a, h, hc, ha, ho, hm⟩ := exists_extendedCross_comp f φ g
    have := hv hc (D := D₀) (D' := D₀) (by
      rw [operation_chain_eq_eqToHom h rfl (ho.trans (eqToHom_refl _ _).symm)]
      exact RootSet.isComap_id_iff.2 rfl) y
    rw [ha, hm] at this
    exact this
  obtain ⟨a, h, hc, ha, ho, hm⟩ := exists_extendedCross f (𝟙 B.chain.algebra)
  have key (y : ι → A.algebra) :
      (v f D y : B.chain.algebra) = V (𝟙 _) fun i => f.map.hom (y i) := by
    have := hv hc (D := D) (D' := D₀) (by
      rw [operation_chain_eq_eqToHom h rfl (ho.trans (eqToHom_refl _ _).symm)]
      exact isComap_eqToHom B.operation_eq D) y
    rw [ha, hm] at this
    exact this
  rw [key, key]
  exact isNilpotent_sub_of_natural hV _ _

/-- **Natural units at chains with a point of affine space** that are one at the point zero have
natural square roots, which are multiplicative if the units are. -/
theorem exists_unit_root [CharZero k]
    (hv : ∀ {A A' : GlobalChain.{u, w} X G} {B B' : ColourChain.{u, w} X G} {f : CrossChain A B}
      {f' : CrossChain A' B'} {a : A ⟶ A'} {h : B ⟶ B'}, f.postcomp h = f'.precomp a →
        ∀ {D : RootSet B.chain.operation} {D' : RootSet B'.chain.operation},
          RootSet.IsComap (ChainPoint.Hom.operation (ColourChain.Hom.chain h)) D D' →
            ∀ z, (ChainPoint.Hom.map (ColourChain.Hom.chain h)).hom (v f D z : B.chain.algebra) =
              v f' D' fun i => (GlobalChain.Hom.map a).hom (z i))
    (h₀ : ∀ {A : GlobalChain.{u, w} X G} {B : ColourChain.{u, w} X G} (f : CrossChain A B)
      (D : RootSet B.chain.operation), v f D 0 = 1) :
    ∃ s : ∀ {A : GlobalChain.{u, w} X G} {B : ColourChain.{u, w} X G}, CrossChain A B →
        RootSet B.chain.operation → (ι → A.algebra) → (B.chain.algebra)ˣ,
      (∀ {A : GlobalChain.{u, w} X G} {B : ColourChain.{u, w} X G} (f : CrossChain A B)
        (D : RootSet B.chain.operation) (z : ι → A.algebra), s f D z ^ 2 = v f D z) ∧
      (∀ {A : GlobalChain.{u, w} X G} {B : ColourChain.{u, w} X G} (f : CrossChain A B)
        (D₁ D₂ D₃ : RootSet B.chain.operation) (z : ι → A.algebra),
          v f D₃ z = v f D₁ z * v f D₂ z → s f D₃ z = s f D₁ z * s f D₂ z) ∧
      ∀ {A A' : GlobalChain.{u, w} X G} {B B' : ColourChain.{u, w} X G} {f : CrossChain A B}
        {f' : CrossChain A' B'} {a : A ⟶ A'} {h : B ⟶ B'}, f.postcomp h = f'.precomp a →
          ∀ {D : RootSet B.chain.operation} {D' : RootSet B'.chain.operation},
            RootSet.IsComap (ChainPoint.Hom.operation (ColourChain.Hom.chain h)) D D' →
              ∀ z, (ChainPoint.Hom.map (ColourChain.Hom.chain h)).hom (s f D z : B.chain.algebra) =
                s f' D' fun i => (GlobalChain.Hom.map a).hom (z i) := by
  obtain ⟨r, hr⟩ := exists_root_of_isNilpotent k
  have key {A : GlobalChain.{u, w} X G} {B : ColourChain.{u, w} X G} (f : CrossChain A B)
      (D : RootSet B.chain.operation) (z : ι → A.algebra) :
      IsNilpotent (1 - (v f D z : B.chain.algebra)) := by
    have := isNilpotent_unit_sub hv f D 0 z
    rwa [h₀, Units.val_one] at this
  refine ⟨fun f D z => r (v f D z), fun f D z => (hr _ (key f D z)).1, fun f D₁ D₂ D₃ z e => ?_,
    fun {_ _ _ _ _ _ _ _} e {D _} hD z => (hr _ (key _ D z)).2.2 _ _ (hv e hD z)⟩
  exact (congrArg r e).trans ((hr _ (key f D₁ z)).2.1 _ (key f D₂ z))

end MainEquivalence
