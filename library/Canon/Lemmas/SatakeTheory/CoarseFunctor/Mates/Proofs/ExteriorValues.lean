import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coefficient.Proofs.TensorArrow
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Mates.ProductArrows

/-!
# Values that are exterior products

Let `G : C ⥤ E` be a monoidal functor and let a fully faithful functor `Ψ : D ⥤ E` identify the
values `R (N, A)` with exterior products `G N ⊗ H A`, and the values `Φ N` with `G N ⊗ L`.  Then
`Φ (N ⊗ c)` is `R (N, T c)` for constant objects `c`, where `H (T c)` is `G c ⊗ L`.  Couniversal
arrows out of exterior products give couniversal arrows out of the values `Φ`.

## Main definitions and results

* `SatakeTheory.CoarseFunctor.exteriorIso`: the identification.
* `SatakeTheory.CoarseFunctor.bijective_productArrow_exteriorIso`: couniversal arrows.
-/

open CategoryTheory Category Functor MonoidalCategory Functor.OplaxMonoidal

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {C P K D E : Type*} [Category* C] [Category* P] [Category* K] [Category* D] [Category* E]
  [MonoidalCategory C] [MonoidalCategory E] {p : P ⥤ C} {Φ : C ⥤ D} {T : P ⥤ K} {R : C × K ⥤ D}
  {Ψ : D ⥤ E} [Ψ.Full] [Ψ.Faithful] {G : C ⥤ E} [G.Monoidal] {H : K ⥤ E} {L : E}
  (b : R ⋙ Ψ ≅ G.prod H ⋙ tensor E) (l : Φ ⋙ Ψ ≅ G ⋙ tensorRight L)
  (i : p ⋙ G ⋙ tensorRight L ≅ T ⋙ H)

/-- Values at products, identified with exterior products. -/
def exteriorIso : (𝟭 C).prod p ⋙ tensor C ⋙ Φ ≅ (𝟭 C).prod T ⋙ R :=
  NatIso.ofComponents (fun x => Ψ.preimageIso (l.app (x.1 ⊗ p.obj x.2) ≪≫
    whiskerRightIso (Monoidal.μIso G x.1 (p.obj x.2)).symm L ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso (G.obj x.1) (i.app x.2) ≪≫ (b.app (x.1, T.obj x.2)).symm)) fun {x y} f => by
    refine Ψ.map_injective ?_
    have h₁ := l.hom.naturality (f.1 ⊗ₘ p.map f.2)
    have h₂ := b.inv.naturality (Prod.mkHom f.1 (T.map f.2))
    have h₃ := i.hom.naturality f.2
    have h₄ := congrArg (· ▷ L) (δ_natural G f.1 (p.map f.2))
    dsimp at h₁ h₂ h₃
    rw [← tensorHom_id] at h₁ h₃
    rw [comp_whiskerRight, comp_whiskerRight, ← tensorHom_id, ← tensorHom_id, ← tensorHom_id,
      ← tensorHom_id] at h₄
    simp only [Functor.map_comp, preimageIso_hom, map_preimage, Iso.trans_hom, Iso.app_hom,
      whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom, Iso.app_inv, Monoidal.μIso_inv, assoc,
      Functor.comp_map, prod_map, tensor_map, Functor.id_map, ← tensorHom_id, ← id_tensorHom]
    rw [reassoc_of% h₁, ← h₂, ← reassoc_of% h₄, associator_naturality_assoc,
      tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc, h₃, comp_id, id_comp]

/-- The exterior product of an arrow. -/
theorem map_productArrow_exteriorIso {c : P} {A : K} (e : T.obj c ⟶ A) (N : C) :
    Ψ.map (productArrow (exteriorIso b l i) e N) =
      l.hom.app (N ⊗ p.obj c) ≫ tensorArrow G N (i.hom.app c ≫ H.map e) ≫ b.inv.app (N, A) := by
  have h := b.inv.naturality (Prod.mkHom (𝟙 N) e)
  have h' : Ψ.map ((exteriorIso b l i).hom.app (N, c)) = _ := Ψ.map_preimage _
  dsimp at h
  rw [productArrow, tensorArrow, Functor.map_comp, h']
  simp [← h]

/-- **Couniversal arrows out of exterior products** are couniversal arrows out of values. -/
theorem bijective_productArrow_exteriorIso {c : P} {A : K} {e : T.obj c ⟶ A} {N : C}
    (h : ∀ U, Function.Bijective fun φ : U ⟶ N ⊗ p.obj c =>
      G.map φ ▷ L ≫ tensorArrow G N (i.hom.app c ≫ H.map e)) (U : C) :
    Function.Bijective fun φ : U ⟶ N ⊗ p.obj c =>
      Φ.map φ ≫ productArrow (exteriorIso b l i) e N := by
  refine (Function.Bijective.of_comp_iff' (FullyFaithful.ofFullyFaithful Ψ).homEquiv.bijective
    _).1 ((congrArg Function.Bijective (funext fun φ => ?_)).mp
      (((l.app U).homCongr (b.app (N, A))).symm.bijective.comp (h U)))
  have h₁ := l.hom.naturality φ
  dsimp at h₁
  simp [map_productArrow_exteriorIso, Iso.homCongr, reassoc_of% h₁, FullyFaithful.homEquiv]

end SatakeTheory.CoarseFunctor
