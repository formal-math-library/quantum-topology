/-
Twists of 1-morphisms of stellar algebras and their composites.
-/
import Canon.Lemmas.Morita.TwistedComposite
import Canon.Morita.StellarComp

/-!
# Composites of twisted 1-morphisms of stellar algebras

Twisting by a unit of the ground ring commutes with composition on either side, and a
2-morphism of stellar algebras is also one between the two twists.

* `Morita.Context.transferMap_smulIso_hom`: the transfer of the automorphism `(c, c⁻¹)`.
* `Morita.Stellar.Hom.twist_comp_φ`, `Morita.Stellar.Hom.comp_twist_φ`,
  `Morita.Stellar.Hom.twist_twist_φ`, `Morita.Stellar.Hom.twist_comp_twist`: twists and
  composition.
* `Morita.Stellar.Hom.transferMapLeft_comp_twist`,
  `Morita.Stellar.Hom.transferMapLeft_assoc_twist`,
  `Morita.Stellar.Hom.transferMapLeft_leftUnitor_twist`,
  `Morita.Stellar.Hom.transferMapLeft_rightUnitor_twist`: 2-morphisms and twists.
-/

universe u

open CategoryTheory Bicategory MulOpposite

namespace Morita

open Bimodule

variable {k : Type u} [CommRing k] {A B C : Alg2.{u} k}

namespace Context

/-- The transfer along `f` of the automorphism `(c, c⁻¹)` of a Morita context is the
automorphism `(c, c⁻¹)` of the transferred context. -/
theorem transferMap_smulIso_hom (c : kˣ) (f : Context A B) (s : Context A A.op) :
    transferMap f (smulIso c s).hom = (smulIso c (transfer f s)).hom :=
  Hom.ext
    (Alg2.hom₂_ext₃' fun (n₁ : f.N.carrier) (m : s.M.carrier) (n₂ : f.N.carrier) =>
      (congrArg (tmul (Alg2.flip f.N).str (s.M ≫ f.N).str n₁)
        (LinearMap.map_smul₂ (tmul s.M.str f.N.str) (c : k) m n₂)).trans
        (map_smul (tmul (Alg2.flip f.N).str (s.M ≫ f.N).str n₁) (c : k)
          (tmul s.M.str f.N.str m n₂)))
    (Alg2.hom₂_ext₃ fun (m₁ : f.M.carrier) (n : s.N.carrier) (m₂ : f.M.carrier) =>
      (congrArg (fun z => tmul (f.M ≫ s.N).str (Alg2.flip f.M).str z m₂)
        (map_smul (tmul f.M.str s.N.str m₁) ((c⁻¹ : kˣ) : k) n)).trans
        (LinearMap.map_smul₂ (tmul (f.M ≫ s.N).str (Alg2.flip f.M).str) ((c⁻¹ : kˣ) : k)
          (tmul f.M.str s.N.str m₁ n) m₂))

/-- The automorphism `(c, c⁻¹)` moves from inside a transfer to the front of a composite. -/
theorem comp_transferMap_smulIso_comp (c : kˣ) (f : Context A B) {r : Context B B.op}
    {s s' : Context A A.op} {t : Context B B.op} (p : r ⟶ transfer f s) (q : s ⟶ s')
    (w : transfer f s' ⟶ t) :
    p ≫ transferMap f ((smulIso c s).hom ≫ q) ≫ w =
      (smulIso c r).hom ≫ p ≫ transferMap f q ≫ w := by
  rw [transferMap_comp, transferMap_smulIso_hom, Category.assoc, ← Category.assoc p,
    ← smulIso_hom_comp, Category.assoc]

/-- The automorphism `(c, c⁻¹)` moves from the last factor to the front of a composite. -/
theorem comp_comp_smulIso_comp (c : kˣ) {r s t u : Context A B} (p : r ⟶ s) (q : s ⟶ t)
    (w : t ⟶ u) : p ≫ q ≫ (smulIso c t).hom ≫ w = (smulIso c r).hom ≫ p ≫ q ≫ w := by
  rw [← Category.assoc q, ← smulIso_hom_comp, Category.assoc, ← Category.assoc p,
    ← smulIso_hom_comp, Category.assoc]

/-- A commutative triangle remains one after multiplying both legs by `(c, c⁻¹)`. -/
theorem comp_smulIso_comp_of_comp_eq (c : kˣ) {r s t : Context A B} {p : r ⟶ s} {q : s ⟶ t}
    {w : r ⟶ t} (h : p ≫ q = w) : p ≫ (smulIso c s).hom ≫ q = (smulIso c r).hom ≫ w := by
  rw [← Category.assoc, ← smulIso_hom_comp, Category.assoc, h]

end Context

namespace Stellar.Hom

variable {S : Stellar A} {T : Stellar B} {U : Stellar C}

/-- A composite with twisted first factor is the twist of the composite. -/
theorem twist_comp_φ (u : kˣ) (F : Hom S T) (G : Hom T U) :
    ((F.twist u).comp G).φ = ((F.comp G).twist u).φ :=
  Iso.ext (Context.comp_transferMap_smulIso_comp u G.f
    (Context.transferComp F.f G.f S.s).hom F.φ.hom G.φ.hom)

/-- A composite with twisted second factor is the twist of the composite. -/
theorem comp_twist_φ (u : kˣ) (F : Hom S T) (G : Hom T U) :
    (F.comp (G.twist u)).φ = ((F.comp G).twist u).φ :=
  Iso.ext (Context.comp_comp_smulIso_comp u (Context.transferComp F.f G.f S.s).hom
    (Context.transferMap G.f F.φ.hom) G.φ.hom)

/-- The twist by a unit of square one is an involution. -/
theorem twist_twist_φ (u : kˣ) (hu : u * u = 1) (F : Hom S T) :
    ((F.twist u).twist u).φ = F.φ := by
  have key : ∀ {r s : Context B B.op} (q : r ⟶ s),
      (Context.smulIso u r).hom ≫ (Context.smulIso u r).hom ≫ q = q := fun q => by
    rw [← Category.assoc, Context.smulIso_hom_comp_self u hu, Category.id_comp]
  exact Iso.ext (key F.φ.hom)

/-- Twisting both factors by a unit of square one does not change a composite. -/
theorem twist_comp_twist (u : kˣ) (hu : u * u = 1) (F : Hom S T) (G : Hom T U) :
    (F.twist u).comp (G.twist u) = F.comp G := by
  have mk_eq : ∀ (f : Context A C) (φ φ' : (S.transfer f).s ≅ U.s) h h', φ = φ' →
      Hom.mk f φ h = (Hom.mk f φ' h' : Hom S U) := by
    intro f φ φ' h h' e
    subst e
    rfl
  exact mk_eq _ _ _ _ _ ((twist_comp_φ u F (G.twist u)).trans
    ((congrArg (fun e : Context.transfer (F.f.comp G.f) S.s ≅ U.s =>
      Context.smulIso u _ ≪≫ e) (comp_twist_φ u F G)).trans
      (twist_twist_φ u hu (F.comp G))))

/-- An isomorphism of Morita contexts compatible with the isomorphisms of two 1-morphisms is
compatible with those of their twists. -/
theorem transferMapLeft_comp_twist (u : kˣ) {F G : Hom S T} {α : F.f ⟶ G.f}
    (h : Context.transferMapLeft α S.s ≫ G.φ.hom = F.φ.hom) :
    Context.transferMapLeft α S.s ≫ (G.twist u).φ.hom = (F.twist u).φ.hom :=
  Context.comp_smulIso_comp_of_comp_eq u h

/-- The associativity isomorphism is compatible with composites twisted by a unit. -/
theorem transferMapLeft_assoc_twist {D : Alg2.{u} k} {V : Stellar D} (u : kˣ) (F : Hom S T)
    (G : Hom T U) (H : Hom U V) :
    Context.transferMapLeft (Context.assoc F.f G.f H.f).hom S.s ≫
        ((F.comp ((G.comp H).twist u)).twist u).φ.hom =
      ((((F.comp G).twist u).comp H).twist u).φ.hom :=
  transferMapLeft_comp_twist u (F := ((F.comp G).twist u).comp H)
    (G := F.comp ((G.comp H).twist u))
    ((congrArg (fun e : Context.transfer (F.f.comp (G.f.comp H.f)) S.s ≅ V.s =>
      Context.transferMapLeft (Context.assoc F.f G.f H.f).hom S.s ≫ e.hom)
      (comp_twist_φ u F (G.comp H))).trans
      ((transferMapLeft_comp_twist u (F := (F.comp G).comp H) (G := F.comp (G.comp H))
        (Context.transferMapLeft_assoc F.f G.f H.f F.φ.hom G.φ.hom H.φ.hom)).trans
        (congrArg Iso.hom (twist_comp_φ u (F.comp G) H)).symm))

/-- The left unit isomorphism is compatible with the composite with a twisted identity, twisted
again by the same unit of square one. -/
theorem transferMapLeft_leftUnitor_twist (u : kˣ) (hu : u * u = 1) (F : Hom S T) :
    Context.transferMapLeft (Context.leftUnitor F.f).hom S.s ≫ F.φ.hom =
      ((((Hom.id S).twist u).comp F).twist u).φ.hom :=
  (Context.transferMapLeft_leftUnitor F.f F.φ.hom).trans
    (congrArg Iso.hom ((congrArg
      (fun e : Context.transfer ((Context.refl A).comp F.f) S.s ≅ T.s =>
        Context.smulIso u _ ≪≫ e) (twist_comp_φ u (Hom.id S) F)).trans
      (twist_twist_φ u hu ((Hom.id S).comp F)))).symm

/-- The right unit isomorphism is compatible with the composite with a twisted identity, twisted
again by the same unit of square one. -/
theorem transferMapLeft_rightUnitor_twist (u : kˣ) (hu : u * u = 1) (F : Hom S T) :
    Context.transferMapLeft (Context.rightUnitor F.f).hom S.s ≫ F.φ.hom =
      ((F.comp ((Hom.id T).twist u)).twist u).φ.hom :=
  (Context.transferMapLeft_rightUnitor F.f F.φ.hom).trans
    (congrArg Iso.hom ((congrArg
      (fun e : Context.transfer (F.f.comp (Context.refl B)) S.s ≅ T.s =>
        Context.smulIso u _ ≪≫ e) (comp_twist_φ u F (Hom.id T))).trans
      (twist_twist_φ u hu (F.comp (Hom.id T))))).symm

end Stellar.Hom

end Morita
