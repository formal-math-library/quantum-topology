import Canon.Lemmas.InfinityCat.DiscreteFibres
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.PointFibration

/-!
# The points of a composite algebra

The lifts of a composite algebra are the points of its value at the identities.  Restriction of
lifted algebras to another shape is the transport of points along a structure map of the algebra,
and the points of an algebra divided into parts are the tuples of points of the parts.

## Main results

* `Supplements.IsCartesianSquare.isEquivalence_fibres`: fibres in a homotopy cartesian square.
* `Supplements.IsMonoidalFibration.rlp_fibrePointAt`: points of algebras are points of values.
* `Supplements.IsMonoidalFibration.exists_isCoCartesianTransformation_restrAlg`: restriction is
  transport.
* `Supplements.IsMonoidalFibration.isEquivalence_fibre_parts`: points of the parts.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open HigherCat HigherCat.Bridge InfinityCat
open SSet (ι₀ ι₁ Edge)

noncomputable section

namespace Supplements

namespace IsCartesianSquare

variable {W X Y Z : SSet.{u}} {a : W ⟶ X} {b : W ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}

/-- The map over an equivalence in a homotopy cartesian square is an equivalence. -/
theorem isEquivalence [SSet.Quasicategory W] [SSet.Quasicategory X]
    (h : IsCartesianSquare a b f g) (hg : IsEquivalence g) : IsEquivalence a :=
  (isEquivalence_iff_isCategoricalEquivalence a).2
    (SSet.isCategoricalEquivalence_of_isWeakEquivalence_coreMap a fun _ =>
      isWeakEquivalence_coreMap_of_coreMap ((isHomotopyPullback_iff_of_isWeakEquivalence_right _ _ _
        (isWeakEquivalence_coreMap_ihom_map hg _)).1 (h.isHomotopyPullback _)).2)

/-- A homotopy cartesian square of isofibrations gives equivalences of the fibres. -/
theorem isEquivalence_fibres {r : ℕ} {X Z : Fin r → SSet.{u}} {ρ : ∀ i, W ⟶ X i}
    {f : ∀ i, X i ⟶ Z i} {ρ' : ∀ i, Y ⟶ Z i}
    (h : IsCartesianSquare (Pi.lift ρ) b (Limits.Pi.map f) (Pi.lift ρ')) (hb : IsIsofibration b)
    (hf : ∀ i, IsIsofibration (f i)) (hρ : ∀ i, ρ i ≫ f i = b ≫ ρ' i) (y : Y _⦋0⦌) :
    IsEquivalence (Pi.lift fun i => fibreMapOver (ρ' i) (ρ i) (hρ i) y) := by
  obtain ⟨_, _, _, -⟩ := id hb
  have (i : Fin r) := (hf i).1
  have (i : Fin r) := (hf i).2.1
  have (i : Fin r) := (hf i).2.2.1
  have := SSet.ChainColimit.quasicategory_stdSimplex.{u} 0
  have (i : Fin r) := quasicategory_fibre (f i) ((ρ' i).app _ y)
  have := quasicategory_fibre b y
  have : SSet.Quasicategory (∏ᶜ fun i => (fibre (f i) ((ρ' i).app _ y) : SSet.{u})) :=
    SSet.quasicategory_pi
  have hy := of_isPullback (isPullback_fibre_const b y) hb
  have H := (h.paste_iff hy.w).1 hy
  refine (((IsCartesianSquare.pi fun i => of_isPullback (isPullback_fibre_const (f i)
    ((ρ' i).app _ y)) (hf i)).paste_iff (d := SSet.stdSimplex.isTerminalObj₀.from _)
      (k := Pi.lift fun _ => 𝟙 (Δ[0] : SSet.{u})) ?_).2 ?_).isEquivalence ?_
  · exact Pi.hom_ext _ _ fun i => SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  · have e₁ : (Pi.lift fun i => fibreMapOver (ρ' i) (ρ i) (hρ i) y) ≫
        (Limits.Pi.map fun i => (fibre (f i) ((ρ' i).app _ y)).ι) = (fibre b y).ι ≫ Pi.lift ρ :=
      Pi.hom_ext _ _ fun i => by simp [fibreMapOver]
    have e₂ : (Pi.lift fun _ => 𝟙 (Δ[0] : SSet.{u})) ≫
        (Limits.Pi.map fun i => SSet.const ((ρ' i).app _ y)) =
          (SSet.const y : (Δ[0] : SSet.{u}) ⟶ Y) ≫ Pi.lift ρ' := Pi.hom_ext _ _ fun i => by
      rw [Category.assoc, Limits.Pi.map_π, Pi.lift_π_assoc, Category.id_comp, Category.assoc,
        Pi.lift_π, SSet.const_comp]
    rwa [e₁, e₂]
  · have : IsIso (Pi.lift fun _ : Fin r => 𝟙 (Δ[0] : SSet.{u})) :=
      ⟨SSet.stdSimplex.isTerminalObj₀.from _, SSet.stdSimplex.isTerminalObj₀.hom_ext _ _,
        Pi.hom_ext _ _ fun _ => SSet.stdSimplex.isTerminalObj₀.hom_ext _ _⟩
    exact isEquivalence_of_isIso _

end IsCartesianSquare

variable {n : ℕ} {k : SegalGamma} {I I' : Fin n → SimplexCategory}

/-- The value of a map of two variables at an edge and a vertex. -/
theorem yonedaEquiv_lift_comp {A B X : SSet.{u}} (F : A ⊗ B ⟶ X) (e : A _⦋1⦌) (b : B _⦋0⦌) :
    SSet.yonedaEquiv (lift (SSet.yonedaEquiv.symm e) (SSet.const b) ≫ F) =
      F.app _ (e, B.σ 0 b) :=
  congrArg (F.app _) (Prod.ext (SSet.yonedaEquiv.apply_symm_apply e)
    (const_app_one (A := Δ[1]) b (SSet.yonedaEquiv (𝟙 _))))

/-- The edge of the shape of algebras from the identities to a map of shapes. -/
def placeEdge (k : SegalGamma) (g : I' ⟶ I) :
    Edge (identityPlace.{u} k I) (place.{u} (𝟙 k) g) :=
  ((Star.rayEdge 0).map (partStar.{u} (fun _ : Fin 1 => 𝟙 k) fun _ => g)).ofEq
    (partStar_centre _ _) (partStar_leaf _ _ 0)

variable {V : SSet.{u}} {q : V ⟶ NFin.{u}}

/-- The structure map of an algebra that belongs to a map of shapes. -/
def structureEdge (g : I' ⟶ I) (t : (composite q k I) _⦋0⦌) :
    Edge ((pointAt (identityPlace k I)).app _ t) ((pointAt (place (𝟙 k) g)).app _ t) :=
  Edge.mk ((algFamily (𝟙 (composite q k I))).app _
    ((placeEdge k g).edge, (composite q k I).σ 0 t))
    ((SSet.δ_naturality_apply _ _ _).symm.trans (congrArg ((algFamily (𝟙 (composite q k I))).app _)
      (Prod.ext (placeEdge k g).src_eq (SSet.δ_comp_σ_succ_apply (0 : Fin 1) t))))
    ((SSet.δ_naturality_apply _ _ _).symm.trans (congrArg ((algFamily (𝟙 (composite q k I))).app _)
      (Prod.ext (placeEdge k g).tgt_eq (SSet.δ_comp_σ_self_apply (0 : Fin 1) t))))

namespace IsMonoidalFibration

variable {W : SSet.{u}} {w : W ⟶ V} (h : IsMonoidalFibration q w)

/-- **The lifts of an algebra are the points of its value** at an initial vertex of the shape. -/
theorem rlp_fibrePointAt {v : (gammaUnder.{u}.obj (op k) ⊗ NDelta.over.{u} I) _⦋0⦌}
    (hv : IsStronglyInitial v) (t : (composite q k I) _⦋0⦌) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (fibreMapOver (pointAt v) (pointAt v)
      (h.forgetAlg_comp_pointAt k I v).symm t) := by
  refine fun K L i (hi : Mono i) => ⟨fun {a b} s => ?_⟩
  have hι : fibreMapOver (pointAt v) (pointAt v) (h.forgetAlg_comp_pointAt k I v).symm t ≫
      (fibre w _).ι = (fibre _ t).ι ≫ pointAt v := SSet.Subcomplex.lift_ι _ _
  obtain ⟨l, hl, hlb, hlx⟩ := h.exists_lift_forgetAlg k I hv i (a ≫ (fibre _ t).ι) (SSet.const t)
    (b ≫ (fibre w _).ι)
    (by rw [Category.assoc, fibre_ι_comp, SSet.comp_const, SSet.comp_const])
    (by rw [Category.assoc, fibre_ι_comp, SSet.comp_const, SSet.const_comp])
    (by rw [← reassoc_of% s.w, hι, Category.assoc])
  refine ⟨⟨SSet.Subcomplex.lift l (range_le_fibre _ _ _ hlb), ?_, ?_⟩⟩
  · rw [← cancel_mono (fibre _ t).ι, Category.assoc, SSet.Subcomplex.lift_ι, hl]
  · rw [← cancel_mono (fibre w _).ι, Category.assoc, hι, ← Category.assoc,
      SSet.Subcomplex.lift_ι, hlx]

/-- **Restriction of lifted algebras is transport of points** along a structure map. -/
theorem exists_isCoCartesianTransformation_restrAlg (g : I' ⟶ I) (t : (composite q k I) _⦋0⦌) :
    ∃ H : (fibre (h.forgetAlg k I) t : SSet.{u}) ⊗ Δ[1] ⟶ W,
      IsCoCartesianTransformation w (structureEdge g t).edge H ∧
        ι₀ ≫ H = (fibre _ t).ι ≫ pointAt (identityPlace k I) ∧
          ι₁ ≫ H = (fibre _ t).ι ≫ pointAt (place (𝟙 k) g) := by
  have hw : algFamily (𝟙 (h.lifted k I)) ≫ w =
      _ ◁ h.forgetAlg k I ≫ algFamily (𝟙 (composite q k I)) := by
    rw [← algFamily_comp, ← h.algFamily_comp_forgetAlg, Category.id_comp, Category.comp_id]
  refine ⟨lift (snd _ _ ≫ SSet.yonedaEquiv.symm (placeEdge k g).edge) (fst _ _ ≫ (fibre _ t).ι) ≫
    algFamily (𝟙 _), ⟨?_, fun x => ?_⟩, ?_, ?_⟩
  · rw [Category.assoc, hw, lift_whiskerLeft_assoc, Category.assoc, fibre_ι_comp, SSet.comp_const]
    refine Eq.trans ?_ (congrArg (snd _ _ ≫ ·)
      (SSet.yonedaEquiv.eq_symm_apply.2 (yonedaEquiv_lift_comp _ (placeEdge k g).edge t)))
    rw [comp_lift_assoc, SSet.comp_const]
  · have e : lift (SSet.const x) (𝟙 Δ[1]) ≫ lift (snd _ _ ≫
        SSet.yonedaEquiv.symm (placeEdge k g).edge) (fst _ _ ≫ (fibre (h.forgetAlg k I) t).ι) =
          lift (SSet.yonedaEquiv.symm (placeEdge k g).edge) (SSet.const x.1) := by
      rw [comp_lift, lift_snd_assoc, lift_fst_assoc, Category.id_comp, SSet.const_comp]
      rfl
    rw [reassoc_of% e, yonedaEquiv_lift_comp]
    exact h.isCoCartesianEdge_algFamily k I (𝟙 _) (placeEdge k g).edge x.1
  · rw [comp_lift_assoc, ι₀_snd_yonedaEquiv_symm, (placeEdge k g).src_eq, SSet.ι₀_fst_assoc,
      pointAt, comp_lift_assoc, SSet.comp_const, Category.comp_id]
  · rw [comp_lift_assoc, ι₁_snd_yonedaEquiv_symm, (placeEdge k g).tgt_eq, SSet.ι₁_fst_assoc,
      pointAt, comp_lift_assoc, SSet.comp_const, Category.comp_id]

/-- **The points of an algebra divided into parts** are the tuples of points of the parts. -/
theorem isEquivalence_fibre_parts (hn : 1 ≤ n) {r : ℕ} {I' : Fin r → Fin n → SimplexCategory}
    (g : ∀ i, I' i ⟶ I) (hg : ∀ i, DeltaN.IsInert ((DeltaN.lift.{u} n).map (g i)))
    (hfg : IsInertPartition fun i => cellsMap.{u} (𝟙 k) (g i)) (t : (composite q k I) _⦋0⦌) :
    IsEquivalence (Pi.lift fun i => fibreMapOver _ _ (restrAlg_comp_forgetAlg h hn (g i)) t) := by
  have hf (I : Fin n → SimplexCategory) : IsIsofibration (h.forgetAlg k I) := by
    have := h.quasicategory_composite k I
    exact isIsofibration_of_isCoCartesianFibration (h.isCoCartesianFibration_forgetAlg k I)
  exact (isCartesianSquare_restrAlg h hn g hg hfg).isEquivalence_fibres (hf I) (fun i => hf (I' i))
    _ t

end IsMonoidalFibration

end Supplements

end
