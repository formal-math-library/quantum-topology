/-
The conjugates of a point span when central 2-morphisms to the identity come from the source.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.LiftHom.PointBasis
import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
import Mathlib.LinearAlgebra.FreeModule.Basic

/-!
# The conjugates of a point span

Let `a` have an adjoint and let every central 2-morphism from an image of an endomorphism of the
unit to the image of the identity come from the source.  Then every central endomorphism of the
image of `a` comes from the source, so that the averaged projection onto the span of the
conjugates of a point that sees all endomorphisms of `a` is the identity: the conjugates span.

* `FarTopology.Fusion.exists_map_eq_of_adjunction`: fullness on endomorphisms of `a`.
* `FarTopology.Fusion.span_pointConj_eq_top`: the conjugates span.
-/

universe z w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans Classical

noncomputable section

namespace FarTopology.Fusion

open HigherFusion HigherFusion.GradedTwoVect PointConjugation UnitTransport

variable {k : Type z} [Field k] {G : Type} [Group G] {ω : (Fin 4 → G) → kˣ}
  {hω : IsNormalizedCocycle ω} {Z : Type u} [Bicategory.{w, v} Z] {MZ : MonoidalBicategory Z}
  {Br : BraidedMonoidalBicategory MZ.toTensorAssociator MZ.pentagonator MZ.associahedron
    MZ.tensorUnit MZ.twoUnitors}
  (K : CentralHomomorphism Br (GradedTwoVect.monoidal ω hω))

section Mate

variable {b c d e : Z}

/-- Whiskering twice on the right. -/
theorem mapRight_mapRight {g g' : b ⟶ c} (θ : K.map g ⟶ K.map g') (f : c ⟶ d) (f' : d ⟶ e) :
    K.map₂ (α_ g f f').inv ≫ mapRight K (mapRight K θ f) f' =
      mapRight K θ (f ≫ f') ≫ K.map₂ (α_ g' f f').inv := by
  rw [← cancel_epi (K.map₂ (α_ g f f').hom), ← Category.assoc, ← K.map₂_comp, Iso.hom_inv_id,
    K.map₂_id, Category.id_comp, ← cancel_mono (K.map₂ (α_ g' f f').hom)]
  simp only [Category.assoc, ← K.map₂_comp, Iso.inv_hom_id, K.map₂_id, Category.comp_id]
  rw [K.map₂_associator, K.map₂_associator]
  simp [mapRight, whisker_exchange_assoc]

/-- Whiskering by an identity on the right. -/
theorem mapRight_rightUnitor {g g' : b ⟶ c} (θ : K.map g ⟶ K.map g') :
    K.map₂ (ρ_ g).hom ≫ θ = mapRight K θ (𝟙 c) ≫ K.map₂ (ρ_ g').hom := by
  rw [K.map₂_right_unitor, K.map₂_right_unitor]
  simp [mapRight, ← whisker_exchange_assoc]

/-- Whiskering on either side commutes. -/
theorem mapRight_exchange {g g' : b ⟶ c} (θ : K.map g ⟶ K.map g') {f f' : c ⟶ d} (η : f ⟶ f') :
    mapRight K θ f ≫ K.map₂ (g' ◁ η) = K.map₂ (g ◁ η) ≫ mapRight K θ f' := by
  rw [K.map₂_whisker_left, K.map₂_whisker_left]
  simp [mapRight, whisker_exchange_assoc]

/-- A 2-morphism is the mate of its mate. -/
theorem eq_mate_mate {g g' : b ⟶ c} {h : c ⟶ b} {η : 𝟙 c ⟶ h ≫ g'} {ε : g' ≫ h ⟶ 𝟙 b}
    (htri : (ρ_ g').inv ≫ g' ◁ η ≫ (α_ g' h g').inv ≫ ε ▷ g' ≫ (λ_ g').hom = 𝟙 g')
    (θ : K.map g ⟶ K.map g') (π : g ≫ h ⟶ 𝟙 b)
    (hπ : K.map₂ π = mapRight K θ h ≫ K.map₂ ε) :
    θ = K.map₂ ((ρ_ g).inv ≫ g ◁ η ≫ (α_ g h g').inv ≫ π ▷ g' ≫ (λ_ g').hom) := by
  simp only [K.map₂_comp]
  rw [← mapRight_map₂ K π g', hπ, mapRight_comp, Category.assoc,
    ← Category.assoc (K.map₂ (α_ g h g').inv), mapRight_mapRight]
  simp only [Category.assoc]
  rw [← Category.assoc (K.map₂ (g ◁ η)), ← mapRight_exchange]
  simp only [Category.assoc]
  rw [mapRight_map₂, ← Category.assoc (K.map₂ (ρ_ g).inv)]
  have h₁ : K.map₂ (ρ_ g).inv ≫ mapRight K θ (𝟙 c) = θ ≫ K.map₂ (ρ_ g').inv := by
    rw [← cancel_mono (K.map₂ (ρ_ g').hom), Category.assoc, Category.assoc,
      ← mapRight_rightUnitor, ← Category.assoc, ← K.map₂_comp, ← K.map₂_comp, Iso.inv_hom_id,
      Iso.inv_hom_id, K.map₂_id, K.map₂_id, Category.id_comp, Category.comp_id]
  rw [h₁]
  simp only [Category.assoc, ← K.map₂_comp]
  rw [htri, K.map₂_id, Category.comp_id]

/-- The triangle identity of an adjunction, written with unitors. -/
theorem right_triangle' {l : c ⟶ b} {r : b ⟶ c} (adj : Bicategory.Adjunction l r) :
    (ρ_ r).inv ≫ r ◁ adj.unit ≫ (α_ r l r).inv ≫ adj.counit ▷ r ≫ (λ_ r).hom = 𝟙 r := by
  calc _ = (ρ_ r).inv ≫ rightZigzag adj.unit adj.counit ≫ (λ_ r).hom := by bicategory
    _ = 𝟙 r := by rw [adj.right_triangle]; simp

end Mate

variable {a : MZ.tensorUnit.unit ⟶ MZ.tensorUnit.unit}

/-- **Central endomorphisms of the image of `a` come from the source.** -/
theorem exists_map_eq_of_adjunction {a' : MZ.tensorUnit.unit ⟶ MZ.tensorUnit.unit}
    (adj : Bicategory.Adjunction a' a)
    (hfull : ∀ (f : MZ.tensorUnit.unit ⟶ MZ.tensorUnit.unit)
      (θ : K.map f ⟶ K.map (𝟙 MZ.tensorUnit.unit)),
      CellCompatible (K.cell f) (K.cell (𝟙 MZ.tensorUnit.unit)) θ → ∃ π, K.map₂ π = θ)
    (θ : K.map a ⟶ K.map a) (hθ : CellCompatible (K.cell a) (K.cell a) θ) :
    ∃ ψ, K.map₂ ψ = θ := by
  have hc : CellCompatible (K.cell (a ≫ a')) (K.cell (𝟙 MZ.tensorUnit.unit))
      (mapRight K θ a' ≫ K.map₂ adj.counit) :=
    CellCompatible.comp (fun x => related_mapRight K (hθ x) a') (K.cell_map₂ _)
  obtain ⟨π, hπ⟩ := hfull _ _ hc
  exact ⟨_, (eq_mate_mate K (right_triangle' adj) θ π hπ).symm⟩

variable {K} [Fintype G] (r : K.map a ⟶ K.map (𝟙 MZ.tensorUnit.unit))

/-- An endomorphism acting as prescribed on the 2-morphisms to a 1-morphism with scalar
endomorphisms. -/
theorem exists_comp_eq {k : Type z} [Field k] {G : Type} {X Y : GradedTwoVect k G}
    {f g : X ⟶ Y} [FiniteDimensional k (f ⟶ g)] (hline : ∀ θ : g ⟶ g, ∃ c : k, θ = c • 𝟙 g)
    (P : (f ⟶ g) →ₗ[k] (f ⟶ g)) : ∃ T : f ⟶ f, ∀ v, T ≫ v = P v := by
  let B := Module.finBasis k (f ⟶ g)
  have hs := fun i => exists_dual_family B.linearIndependent hline i
  choose s hs using hs
  refine ⟨∑ i, P (B i) ≫ s i, fun v => ?_⟩
  let L : (f ⟶ g) →ₗ[k] (f ⟶ g) := Linear.leftComp k g (∑ i, P (B i) ≫ s i)
  suffices h : L = P from LinearMap.congr_fun h v
  refine B.ext fun j => ?_
  change (∑ i, P (B i) ≫ s i) ≫ B j = P (B j)
  rw [Preadditive.sum_comp, Finset.sum_eq_single j]
  · rw [Category.assoc, hs j j, if_pos rfl, Category.comp_id]
  · intro i _ hi
    rw [Category.assoc, hs i j, if_neg (Ne.symm hi), Limits.comp_zero]
  · exact fun h => absurd (Finset.mem_univ _) h

/-- A compatible endomorphism that fixes `r` and sends everything into the span of the conjugates
of `r`. -/
theorem exists_average_fixed {k : Type z} [Field k] {G : Type} [Group G] [Fintype G]
    {ω : (Fin 4 → G) → kˣ} {hω : IsNormalizedCocycle ω} {b b' : GradedTwoVect k G}
    {h : TwoHalfBraiding (monoidal ω hω) b} {h' : TwoHalfBraiding (monoidal ω hω) b'}
    (F H : TwoHalfBraiding.Hom h h') (hG : (Fintype.card G : k) ≠ 0)
    (hline : ∀ θ : H.hom ⟶ H.hom, ∃ c : k, θ = c • 𝟙 H.hom) (r : F.hom ⟶ H.hom) :
    ∃ T : F.hom ⟶ F.hom, CellCompatible F.cell F.cell T ∧ T ≫ r = r ∧
      ∀ v, T ≫ v ∈ Submodule.span k (Set.range fun x => conj F H x r) := by
  have : FiniteDimensional k (F.hom ⟶ H.hom) :=
    ((inferInstance : LocallyLinear k (GradedTwoVect k G)).homFinite _ _).finiteDimensional_hom _ _
  let W := Submodule.span k (Set.range fun x => conj F H x r)
  have hmem : ∀ x, conj F H x r ∈ W := fun x => Submodule.subset_span ⟨x, rfl⟩
  have hstab : ∀ x, ∀ v ∈ W, conj F H x v ∈ W := fun x v hv => by
    induction hv using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨y, rfl⟩ := hu
      simp only [conj_conj]
      exact hmem (y * x)
    | zero => rw [map_zero]; exact W.zero_mem
    | add u u' _ _ hu hu' => rw [map_add]; exact W.add_mem hu hu'
    | smul l u _ hu => rw [map_smul]; exact W.smul_mem l hu
  obtain ⟨p, hp⟩ := W.subtype.exists_leftInverse_of_injective W.ker_subtype
  obtain ⟨T₀, hT₀⟩ := exists_comp_eq hline (W.subtype.comp p)
  have hconj : ∀ x v,
      conj F F x T₀ ≫ v = conj F H x (W.subtype (p (conj F H x⁻¹ v))) := fun x v => by
    have hv : conj F H x (conj F H x⁻¹ v) = v := by rw [conj_conj, inv_mul_cancel, conj_one]
    conv_lhs => rw [← hv]
    rw [← conj_comp (F := F) (H := F) (K := H), hT₀]
    rfl
  refine ⟨average F F T₀, cellCompatible_average T₀, ?_, fun v => ?_⟩
  · have hx : ∀ x, conj F F x T₀ ≫ r = r := fun x => by
      have hpr : p (W.subtype ⟨conj F H x⁻¹ r, hmem x⁻¹⟩) = ⟨conj F H x⁻¹ r, hmem x⁻¹⟩ :=
        LinearMap.congr_fun hp _
      rw [hconj x r, show conj F H x⁻¹ r = W.subtype ⟨conj F H x⁻¹ r, hmem x⁻¹⟩ from rfl, hpr]
      change conj F H x (conj F H x⁻¹ r) = r
      rw [conj_conj, inv_mul_cancel, conj_one]
    rw [average_apply, Linear.smul_comp, Preadditive.sum_comp, Finset.sum_congr rfl fun x _ => hx x,
      Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul k, smul_smul,
      inv_mul_cancel₀ hG, one_smul]
  · rw [average_apply, Linear.smul_comp, Preadditive.sum_comp]
    exact W.smul_mem _ (Submodule.sum_mem _ fun x _ => by
      rw [hconj x v]
      exact hstab x _ (Subtype.prop _))

/-- **The conjugates of a point span.** -/
theorem span_pointConj_eq_top (hG : (Fintype.card G : k) ≠ 0)
    (h₁ : Function.Injective fun φ : a ⟶ a => K.map₂ φ ≫ r)
    (hfull : ∀ θ : K.map a ⟶ K.map a, CellCompatible (K.cell a) (K.cell a) θ →
      ∃ ψ, K.map₂ ψ = θ) :
    Submodule.span k (Set.range (pointConj K r)) = ⊤ := by
  obtain ⟨T, hT, hTr, hTv⟩ := exists_average_fixed ((K.lift _ _).obj a)
    ((K.lift _ _).obj (𝟙 MZ.tensorUnit.unit)) hG (exists_smul_id_map_unit K) r
  obtain ⟨ψ, hψ⟩ := hfull T hT
  have hψ1 : ψ = 𝟙 a := h₁ (by
    change K.map₂ ψ ≫ r = K.map₂ (𝟙 a) ≫ r
    rw [hψ, K.map₂_id, Category.id_comp]
    exact hTr)
  refine Submodule.eq_top_iff'.2 fun v => ?_
  have hT1 : T = 𝟙 (K.map a) := by rw [← hψ, hψ1, K.map₂_id]
  have := hTv v
  rw [hT1] at this
  exact (Category.id_comp v) ▸ this

end FarTopology.Fusion

end
