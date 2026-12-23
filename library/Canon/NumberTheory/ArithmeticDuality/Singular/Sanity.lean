import Canon.NumberTheory.ArithmeticDuality.Singular
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.RingTheory.OrderOfVanishing.Noetherian

universe w' v u

open CategoryTheory Limits Opposite Abelian

noncomputable section

local notation "ℚ/ℤ" => ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)

/-- Fulton's order on `ℚ_p = Frac(ℤ_p)` (a smooth point: `ℤ_p` is a discrete valuation ring)
is the normalised valuation: `ord(p) = 1`. -/
theorem Ring.ordFrac_padicInt_p (p : ℕ) [Fact p.Prime] :
    Ring.ordFrac ℤ_[p] (algebraMap ℤ_[p] ℚ_[p] p) = WithZero.exp 1 :=
  Ring.ordFrac_irreducible (R := ℤ_[p]) (K := ℚ_[p]) PadicInt.irreducible_p

namespace AlgebraicGeometry.Scheme

variable {X η : Scheme.{u}}

/-- With no points `Z`, `⊕_{z ∈ Z} i_{z*}ℤ` is the zero sheaf: every group of sections is
trivial. -/
theorem closedFibreSections_empty_subsingleton (V : X.Etale) :
    Subsingleton ((closedFibreSections (∅ : Set X)).obj (op V)) :=
  ⟨fun _ _ => Subtype.ext (funext fun w => absurd w.2 (Set.notMem_empty _))⟩

/-- For a single point `x`, `i_{x*}ℤ(V)` is every function on the fibre `V_x`: the direct sum
over one point imposes no finiteness. -/
theorem closedFibreSubgroup_singleton_eq_top (x : X) (V : X.Etale) :
    closedFibreSubgroup {x} V = ⊤ := by
  refine (AddSubgroup.eq_top_iff' _).2 ?_
  intro s v
  exact ⟨⊤, trivial, (Set.finite_singleton x).subset (by rintro _ ⟨w, -, rfl⟩; exact w.2)⟩

/-- Over a quasi-compact `V`, a section of `⊕_{z ∈ Z} i_{z*}ℤ` is nonzero over only finitely
many `z` (a direct sum, not a product). -/
theorem closedFibreSubgroup_finite_of_compactSpace (Z : Set X) (V : X.Etale)
    [CompactSpace V.left] (s : closedFibreSubgroup Z V) :
    ((fun w => V.hom.base w.1) '' {w | s.1 w ≠ 0}).Finite := by
  have hs : ∀ v : V.left, ∃ W : V.left.Opens, v ∈ W ∧
      ((fun w => V.hom.base w.1) '' {w | w.1 ∈ W ∧ s.1 w ≠ 0}).Finite := s.2
  choose W hvW hW using hs
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun v => (W v : Set V.left))
    (fun v => (W v).isOpen) (fun v _ => Set.mem_iUnion.2 ⟨v, hvW v⟩)
  refine (t.finite_toSet.biUnion fun v _ => hW v).subset ?_
  rintro _ ⟨w, hw, rfl⟩
  obtain ⟨v, hv, hwv⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ w.1))
  exact Set.mem_biUnion hv ⟨w, ⟨hwv, hw⟩, rfl⟩

/-- Degenerate witness: with no points `Z` the order map is `0` (Fulton's law is vacuous). -/
def Hom.OrderMap.ofEmpty (j : η ⟶ X) : j.OrderMap ∅ where
  hom := 0
  hom_apply _ _ hv := absurd hv (Set.notMem_empty _)

/-- A section that is a unit of the local ring `O_{V,v}` has order `0` at `v`. -/
theorem Hom.OrderMap.hom_apply_of_isUnit {j : η ⟶ X} {Z : Set X} (O : j.OrderMap Z)
    (V : X.Etale) (v : V.left) (hv : V.hom.base v ∈ Z) (h : Γ(pullback V.hom j, ⊤)ˣ)
    (c : V.left.presheaf.stalk v) (hc : IsUnit c)
    (hh : (pullback.map _ j V.hom j (V.left.fromSpecStalk v) (𝟙 η) (𝟙 X) (by simp)
        (by simp)).appTop.hom h =
      ((ΓSpecIso _).inv ≫ (pullback.fst (V.left.fromSpecStalk v ≫ V.hom) j).appTop).hom c) :
    ((O.hom.app (op V)).hom (Additive.ofMul h) : closedFibreSubgroup Z V).1 ⟨v, hv⟩ = 0 := by
  rw [O.hom_apply V v hv h c 1 hc.mem_nonZeroDivisors (one_mem _)
    (by rw [map_one, mul_one]; exact hh), Ring.ord_of_isUnit hc, Ring.ord_one]
  rfl

/-- A section equal in `O_{V,v}` to an element `π` with `length(O_{V,v}/(π)) = 1` (a
uniformiser at a smooth point) has order `+1` at `v`: zeros count positively. -/
theorem Hom.OrderMap.hom_apply_of_ord_eq_one {j : η ⟶ X} {Z : Set X} (O : j.OrderMap Z)
    (V : X.Etale) (v : V.left) (hv : V.hom.base v ∈ Z) (h : Γ(pullback V.hom j, ⊤)ˣ)
    (π : V.left.presheaf.stalk v) (hπ : π ∈ nonZeroDivisors _) (hord : Ring.ord _ π = 1)
    (hh : (pullback.map _ j V.hom j (V.left.fromSpecStalk v) (𝟙 η) (𝟙 X) (by simp)
        (by simp)).appTop.hom h =
      ((ΓSpecIso _).inv ≫ (pullback.fst (V.left.fromSpecStalk v ≫ V.hom) j).appTop).hom π) :
    ((O.hom.app (op V)).hom (Additive.ofMul h) : closedFibreSubgroup Z V).1 ⟨v, hv⟩ = 1 := by
  rw [O.hom_apply V v hv h π 1 hπ (one_mem _) (by rw [map_one, mul_one]; exact hh), hord,
    Ring.ord_one]
  rfl

/-- `G` is Mathlib's two-term complex on `ord`, in degrees `0` and `1`. -/
theorem Hom.OrderMap.complex_eq_double {j : η ⟶ X} {Z : Set X} (O : j.OrderMap Z) :
    O.complex = HomologicalComplex.double O.hom (show (ComplexShape.up ℤ).Rel 0 1 from rfl) :=
  rfl

/-- The differential `G^0 → G^1` of `G` is `ord`. -/
theorem Hom.OrderMap.complex_d {j : η ⟶ X} {Z : Set X} (O : j.OrderMap Z) :
    O.complex.d 0 1 = (HomologicalComplex.doubleXIso₀ O.hom rfl).hom ≫ O.hom ≫
      (HomologicalComplex.doubleXIso₁ O.hom rfl (by decide)).inv :=
  HomologicalComplex.double_d O.hom rfl (by decide)

/-- `G` is concentrated in degrees `0` and `1`: its degree-`2` term is zero. -/
theorem Hom.OrderMap.isZero_complex_X_two {j : η ⟶ X} {Z : Set X} (O : j.OrderMap Z) :
    IsZero (O.complex.X 2) :=
  HomologicalComplex.isZero_double_X O.hom rfl 2 (by decide) (by decide)

end AlgebraicGeometry.Scheme

/-- With `e = −1 : ℚ/ℤ ≅ ℚ/ℤ` and `t` the identity, the trace is `−1`: at `1/3` it is `−1/3`
(`≠ 1/3`, so the inverse of `e` is really applied). -/
theorem AddEquiv.transferTrace_neg_third :
    AddEquiv.transferTrace (AddEquiv.neg (ℚ/ℤ)) (AddEquiv.refl _)
      (QuotientAddGroup.mk (1 / 3 : ℚ)) = -QuotientAddGroup.mk (1 / 3 : ℚ) :=
  rfl

/-- The transferred trace restricts to `t` along `e`: `tr(e(a)) = t(a)`. -/
theorem AddEquiv.transferTrace_apply_apply {A H : Type*} [AddCommGroup A] [AddCommGroup H]
    (e : A ≃+ H) (t : A ≃+ ℚ/ℤ) (a : A) : AddEquiv.transferTrace e t (e a) = t a :=
  congrArg t (e.symm_apply_apply a)

namespace CategoryTheory.Sheaf

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [HasSheafify J AddCommGrpCat.{v}] [HasExt.{w'} (Sheaf J AddCommGrpCat.{v})]

/-- `α^0(X, G_m)` sends the identity class `1 ∈ Ext^0(G_m, G_m)` to the trace: `α(1)(y) = tr(y)`. -/
theorem localDualityMap_mk₀_id {U T : C} (j : U ⟶ T) (Gm : Sheaf J AddCommGrpCat.{v})
    (tr : cohomologyWithSupports j Gm 3 ≃+ ℚ/ℤ) (y : cohomologyWithSupports j Gm 3) :
    localDualityMap j Gm Gm 0 3 rfl tr (Ext.mk₀ (𝟙 Gm)) y = tr y :=
  congrArg tr (Ext.comp_mk₀_id y)

/-- Degree-`0` naturality: for `φ : F ⟶ G_m`, `α^0(φ)(y) = tr(H^3_x(φ)(y))`, where
`H^3_x(φ) : H^3_x(X, F) → H^3_x(X, G_m)` is composition with `φ`. -/
theorem localDualityMap_mk₀ {U T : C} (j : U ⟶ T) (F Gm : Sheaf J AddCommGrpCat.{v})
    (φ : F ⟶ Gm) (tr : cohomologyWithSupports j Gm 3 ≃+ ℚ/ℤ)
    (y : cohomologyWithSupports j F 3) :
    localDualityMap j F Gm 0 3 rfl tr (Ext.mk₀ φ) y = tr (y.comp (Ext.mk₀ φ) (add_zero 3)) :=
  rfl

/-- `α^r` is the Ext pairing followed by the trace, via Mathlib's `AddMonoidHom.compHom`. -/
theorem localDualityMap_eq_compHom {U T : C} (j : U ⟶ T) (F Gm : Sheaf J AddCommGrpCat.{v})
    (r s : ℕ) (h : s + r = 3) (tr : cohomologyWithSupports j Gm 3 ≃+ ℚ/ℤ) :
    localDualityMap j F Gm r s h tr =
      (AddMonoidHom.compHom tr.toAddMonoidHom).comp (extSupportPairing j F Gm r s 3 h) :=
  rfl

end CategoryTheory.Sheaf
