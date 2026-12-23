import Canon.AlgebraicGeometry.Morphisms.Normalization
import Canon.NumberTheory.ArithmeticDuality.ArtinVerdier
import Mathlib.Algebra.Homology.Double
import Mathlib.RingTheory.OrderOfVanishing.Basic

universe w' v u

open CategoryTheory Limits Opposite Abelian

noncomputable section

local notation "ℚ/ℤ" => ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)

namespace AlgebraicGeometry.Scheme

variable {X η : Scheme.{u}}

/-- The sections over `V` of `⊕_{z ∈ Z} i_{z*}ℤ` on `X_et`, for a set `Z` of points of `X`
(closed points in the source): the functions `s` on the points of `V` lying over `Z` such that
every point of `V` has an open neighbourhood `W` with `{z | s ≠ 0 at some point of W over z}`
finite.
See more: milne-adt, §1 'Singular schemes', prose, before Lemma 1.12.
See more: milne-adt, §6, p. 206, prose, before Lemma 6.1.
Catalogue: nt-con-order-homomorphism-ord-j-gm-i-z-and-the-complex-g-j-gm-i-z-f.
Catalogue: nt-con-the-complex-g-replacing-g-m-on-a-singular-scheme. -/
def closedFibreSubgroup (Z : Set X) (V : X.Etale) :
    AddSubgroup ({v : V.left // V.hom.base v ∈ Z} → ℤ) where
  carrier := {s | ∀ v : V.left, ∃ W : V.left.Opens, v ∈ W ∧
    ((fun w => V.hom.base w.1) '' {w | w.1 ∈ W ∧ s w ≠ 0}).Finite}
  zero_mem' := fun _ => ⟨⊤, trivial, Set.finite_empty.subset fun _ ⟨_, ⟨_, hw⟩, _⟩ => absurd rfl hw⟩
  add_mem' := fun {s t} hs ht v => by
    obtain ⟨W, hv, hW⟩ := hs v
    obtain ⟨W', hv', hW'⟩ := ht v
    refine ⟨W ⊓ W', ⟨hv, hv'⟩, (hW.union hW').subset ?_⟩
    rintro _ ⟨w, ⟨⟨hw, hw'⟩, hst⟩, rfl⟩
    by_cases h : s w = 0
    · exact Or.inr ⟨w, ⟨hw', by rwa [Pi.add_apply, h, zero_add] at hst⟩, rfl⟩
    · exact Or.inl ⟨w, ⟨hw, h⟩, rfl⟩
  neg_mem' := fun {s} hs v => by simpa only [Pi.neg_apply, neg_ne_zero] using hs v

/-- The sheaf `⊕_{z ∈ Z} i_{z*}ℤ` on `X_et`: `V ↦ closedFibreSubgroup Z V`, restriction along
`V' → V` being precomposition (`i_{z*}ℤ(V) = ℤ^{V_z}`, the fibre `V_z` being discrete).
See more: milne-adt, §1 'Singular schemes', prose, before Lemma 1.12.
See more: milne-adt, §6, p. 206, prose, before Lemma 6.1.
Catalogue: nt-con-order-homomorphism-ord-j-gm-i-z-and-the-complex-g-j-gm-i-z-f.
Catalogue: nt-con-the-complex-g-replacing-g-m-on-a-singular-scheme. -/
def closedFibreSections (Z : Set X) : X.Etaleᵒᵖ ⥤ AddCommGrpCat.{u} where
  obj V := AddCommGrpCat.of (closedFibreSubgroup Z V.unop)
  map {V V'} φ :=
    have hφ (x : V'.unop.left) : V.unop.hom.base (φ.unop.left.base x) = V'.unop.hom.base x :=
      congrArg (fun f => f.base x) (show φ.unop.left ≫ V.unop.hom = V'.unop.hom by
        simpa only [Functor.const_obj_obj, Functor.id_obj, Functor.id_map,
          CostructuredArrow.right_eq_id, Functor.const_obj_map, Category.comp_id] using φ.unop.w)
    AddCommGrpCat.ofHom
    { toFun := fun (s : closedFibreSubgroup Z V.unop) =>
        ⟨fun w => s.1 ⟨φ.unop.left.base w.1, (hφ w.1).symm ▸ w.2⟩, fun v => by
          obtain ⟨W, hv, hW⟩ := s.2 (φ.unop.left.base v)
          refine ⟨φ.unop.left ⁻¹ᵁ W, hv, hW.subset ?_⟩
          rintro _ ⟨w, ⟨hw, hs⟩, rfl⟩
          exact ⟨⟨φ.unop.left.base w.1, (hφ w.1).symm ▸ w.2⟩, ⟨hw, hs⟩, hφ w.1⟩⟩
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The order homomorphism `ord : j_*G_m → ⊕_{z ∈ Z} i_{z*}ℤ` on `X_et`, `j : η → X` the
generic point(s): a morphism of presheaves obeying Fulton's law. For `V` étale over `X`, a point
`v` of `V` over `Z` and a unit `h` of `Γ(V ×_X η)`, if the image of `h` in
`Γ(Spec O_{V,v} ×_X η)` is `a/b` with `a, b` nonzerodivisors of `O_{V,v}`, then the `v`-component
of `ord(h)` is `length(O_{V,v}/(a)) − length(O_{V,v}/(b))`. Milne: `X = Spec R` henselian local
of dimension one, `Z = {x}` (II §1), or `X = U` a curve, `Z = U^0` (II §6).
See more: milne-adt, §1 'Singular schemes', prose, before Lemma 1.12.
See more: milne-adt, §6, p. 206, prose, before Lemma 6.1.
Catalogue: nt-con-order-homomorphism-ord-j-gm-i-z-and-the-complex-g-j-gm-i-z-f.
Catalogue: nt-con-the-complex-g-replacing-g-m-on-a-singular-scheme. -/
structure Hom.OrderMap (j : η ⟶ X) (Z : Set X) where
  /-- The morphism `ord : j_*G_m ⟶ ⊕_{z ∈ Z} i_{z*}ℤ`. -/
  hom : (j.etaleDirectImage AddCommGrpCat.{u}).obj η.etaleUnits ⟶ closedFibreSections Z
  /-- Fulton's law: `ord_v(a/b) = length(O_{V,v}/(a)) − length(O_{V,v}/(b))`. -/
  hom_apply (V : X.Etale) (v : V.left) (hv : V.hom.base v ∈ Z) (h : Γ(pullback V.hom j, ⊤)ˣ)
    (a b : V.left.presheaf.stalk v) (ha : a ∈ nonZeroDivisors _) (hb : b ∈ nonZeroDivisors _)
    (hab : (pullback.map _ j V.hom j (V.left.fromSpecStalk v) (𝟙 η) (𝟙 X) (Category.comp_id _)
        ((Category.comp_id j).trans (Category.id_comp j).symm)).appTop.hom h *
          ((ΓSpecIso _).inv ≫ (pullback.fst _ j).appTop).hom b =
      ((ΓSpecIso _).inv ≫ (pullback.fst (V.left.fromSpecStalk v ≫ V.hom) j).appTop).hom a) :
    ((hom.app (op V)).hom (Additive.ofMul h) : closedFibreSubgroup Z V).1 ⟨v, hv⟩ =
      ((Ring.ord _ a).toNat : ℤ) - (Ring.ord _ b).toNat

/-- The complex `G = [j_*G_m --ord--> ⊕_{z ∈ Z} i_{z*}ℤ]` in degrees `0` and `1`, replacing `G_m`
on a singular scheme.
See more: milne-adt, §1 'Singular schemes', prose, before Lemma 1.12.
See more: milne-adt, §6, p. 206, prose, before Lemma 6.1.
Catalogue: nt-con-order-homomorphism-ord-j-gm-i-z-and-the-complex-g-j-gm-i-z-f.
Catalogue: nt-con-the-complex-g-replacing-g-m-on-a-singular-scheme. -/
def Hom.OrderMap.complex {j : η ⟶ X} {Z : Set X} (O : j.OrderMap Z) :
    CochainComplex (X.Etaleᵒᵖ ⥤ AddCommGrpCat.{u}) ℤ :=
  HomologicalComplex.double O.hom (show (ComplexShape.up ℤ).Rel 0 1 from rfl)

end AlgebraicGeometry.Scheme

/-- The trace `H ≅ ℚ/ℤ` obtained from an isomorphism `e : A ≅ H` and an invariant map
`t : A ≅ ℚ/ℤ` as `t ∘ e⁻¹`. Milne: `H = H^3_x(X, G)`, `e` the isomorphism
`H^2(x, ℤ) ≅ H^3_x(X, G)` of Lemma 1.12(b), `t = inv_k` (singular `X`); `H = H^3_x(X, G_m)` with
`e : H^2(x, ℤ) ≅ H^3_x(X, G_m)` (Remark 1.7(b)) and `t = inv_k`, or
`e : H^2(u, G_m) ≅ H^3_x(X, G_m)` (Proposition 1.5) and `t = inv_K`; `H = H^3_c(U_fl, G_m)` with
`e` the comparison with `H^3_c(U_et, G_m)` and `t` its trace.
See more: milne-adt, §1 'Singular schemes', prose, after Lemma 1.12.
See more: milne-adt, §1, unnumbered, 'The duality theorem' (Chapter II).
See more: milne-adt, §3, prose (before Theorem 3.1).
Catalogue: nt-con-trace-map-h-3-x-x-gm-q-z-for-a-singular-henselian-curve.
Catalogue: nt-con-trace-map-hx-3-x-gm-q-z.
Catalogue: nt-con-canonical-pairing-ext-r-u-f-gm-hc-3-r-u-f-q-z-for-the-number. -/
def AddEquiv.transferTrace {A H : Type*} [AddCommGroup A] [AddCommGroup H] (e : A ≃+ H)
    (t : A ≃+ ℚ/ℤ) : H ≃+ ℚ/ℤ :=
  e.symm.trans t

namespace CategoryTheory.Sheaf

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [HasSheafify J AddCommGrpCat.{v}] [HasExt.{w'} (Sheaf J AddCommGrpCat.{v})]

/-- `α^r(X, F) : Ext^r_X(F, G_m) → H^{3-r}_x(X, F)^∨`, `α(a)(y) = tr(a · y)`: the Ext pairing
`Ext^r_X(F, G_m) × H^s_x(X, F) → H^3_x(X, G_m)` (with `H^s_x(X, F) = Ext^s_X(i_*ℤ, F)`),
`s + r = 3`, followed by the trace `tr : H^3_x(X, G_m) ≅ ℚ/ℤ`.
See more: milne-adt, §1, unnumbered, 'The duality theorem' (Chapter II).
Catalogue: nt-con-canonical-pairing-and-duality-map-r-x-f-ext-x-r-f-gm-hx-3-r. -/
def localDualityMap {U T : C} (j : U ⟶ T) (F Gm : Sheaf J AddCommGrpCat.{v}) (r s : ℕ)
    (h : s + r = 3) (tr : cohomologyWithSupports j Gm 3 ≃+ ℚ/ℤ) :
    Ext F Gm r →+ cohomologyWithSupports j F s →+ ℚ/ℤ :=
  (AddMonoidHom.compHom tr.toAddMonoidHom).comp (extSupportPairing j F Gm r s 3 h)

end CategoryTheory.Sheaf
