import Canon.Lemmas.MainEquivalence.CompactValues.Proofs.FramePaths
import Canon.Lemmas.MainEquivalence.CompactValues.Proofs.TransportedImages
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.FibreProductEquivalences

/-!
# Transport along frames

Let `v : BM ⟶ BL` be a map of prestacks and `σ` a family of local systems with values in `BM`.
Local systems with frames are pairs of local systems with values in `BL` with a path between them.
The functions along the diagonal change base to them, and the vectors of sheaves on the first local
system are those on the second, transported along the frame.

## Main results

* `SatakeTheory.MainEquivalence.exists_frameTransport`: transport along frames.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.Prestack LanglandsStatement LanglandsSpectral
  MonoidalCategory Functor.OplaxMonoidal

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] {X : Over (AlgebraicGeometry.Spec (CommRingCat.of k))}
  {BM BL S : Prestack k} {v : BM ⟶ BL} {σ : S ⟶ localSystems X BM}

/-- The local system with values in `BM`. -/
theorem frameSystems_fst : frameSystems v σ ≫ localSystemsMap X (fibreProduct.fst v (𝟙 BL)) =
    fibreProduct.fst (localSystemsMap X v) (σ ≫ localSystemsMap X v) := by
  rw [frameSystems, Category.assoc, ← localSystemsFibreProductIso_hom_fst, Iso.inv_hom_id_assoc,
    fibreProduct.mapRight_fst]

/-- Constant paths are an equivalence. -/
theorem isPointwiseEquivalence_constantFrame : IsPointwiseEquivalence (constantFrame v) :=
  isPointwiseEquivalence_of_section (fibreProduct.lift_fst _ _ _)
    ((isPointwiseEquivalence_id BL).rlp_monomorphisms_fst v)

/-- **Transport along frames.**  The functions along the diagonal of the local systems change base
to the frames. -/
theorem exists_frameTransport [CharZero k] (hL : HasAffineDiagonal (localSystems X BL).proj)
    {w : prod (localSystems X BM) S ⟶ localSystems X (prod BL BL)}
    (hw : w ≫ localSystemsMap X (prod.fst BL BL) = prod.fst _ _ ≫ localSystemsMap X v)
    (hw' : w ≫ localSystemsMap X (prod.snd BL BL) = prod.snd _ _ ≫ σ ≫ localSystemsMap X v)
    {A : sheafColours (localSystems X (prod BL BL))}
    {β : (colourPullback (localSystemsMap X (prod.lift (𝟙 BL) (𝟙 BL)))).obj A ⟶ 𝟙_ _}
    (hβ : IsDirectImage (localSystemsMap X (prod.lift (𝟙 BL) (𝟙 BL))) β)
    {ρ : fibreProduct (localSystemsMap X v) (σ ≫ localSystemsMap X v) ⟶ prod (localSystems X BM) S}
    (hρ : ρ = Prestack.prod.lift (fibreProduct.fst _ _) (fibreProduct.snd _ _)) :
    ∃ Θ : colourPullback (localSystemsMap X (prod.lift (𝟙 BL) (𝟙 BL))) ⋙
        colourPullback (fibreProduct.snd (localSystemsMap X v) (σ ≫ localSystemsMap X v) ≫
          σ ≫ localSystemsMap X v) ≅ colourPullback w ⋙ colourPullback ρ,
      NatTrans.IsMonoidal Θ.hom ∧
      IsDirectImage ρ (Θ.inv.app A ≫ (colourPullback (fibreProduct.snd (localSystemsMap X v)
        (σ ≫ localSystemsMap X v) ≫ σ ≫ localSystemsMap X v)).map β ≫ η (colourPullback
          (fibreProduct.snd (localSystemsMap X v) (σ ≫ localSystemsMap X v) ≫
            σ ≫ localSystemsMap X v))) ∧
      -- sheaves on the second local system
      (∀ N, ∃ h, Θ.hom.app ((colourPullback (localSystemsMap X (prod.snd BL BL))).obj N) =
        eqToHom h) ∧
      -- vectors of sheaves on the first local system
      ∀ (N : sheafColours (localSystems X BL))
        (x : 𝟙_ _ ⟶ (colourPullback (localSystemsMap X (fibreProduct.snd v (𝟙 BL)))).obj N),
        ∃ h₁ h₂, restrictSheafVector (frameSystems_snd v σ) x ≫ eqToHom h₁ ≫
          Θ.hom.app ((colourPullback (localSystemsMap X (prod.fst BL BL))).obj N) =
            restrictSheafVector (Eq.refl (fibreProduct.fst (localSystemsMap X v)
              (σ ≫ localSystemsMap X v) ≫ localSystemsMap X v)) (restrictSheafVector
                ((localSystemsMap_comp X _ _).symm.trans (congrArg (localSystemsMap X)
                  (constantFrame_snd v))) x) ≫ eqToHom h₂ := by
  obtain ⟨D, c, s, e, p, hc, hcs, hce, hes, he, he', hp, hps, hpe, hsq⟩ :=
    exists_framePaths hL hw hw' hρ
  have hd₁ : localSystemsMap X (prod.lift (𝟙 BL) (𝟙 BL)) ≫ localSystemsMap X (prod.fst BL BL) =
      𝟙 _ := by rw [← localSystemsMap_comp, Prestack.prod.lift_fst, localSystemsMap_id]
  have hd₂ : localSystemsMap X (prod.lift (𝟙 BL) (𝟙 BL)) ≫ localSystemsMap X (prod.snd BL BL) =
      𝟙 _ := by rw [← localSystemsMap_comp, Prestack.prod.lift_snd, localSystemsMap_id]
  obtain ⟨i, hi, hi'⟩ := exists_colourPullback_iso_of_comp_eq hc
    (a := s ≫ localSystemsMap X (prod.lift (𝟙 BL) (𝟙 BL))) (b := e)
      (by rw [← Category.assoc, hcs, Category.id_comp, hce])
  obtain ⟨Θ, hΘ, hΘβ, hΘi⟩ := IsDirectImage.exists_transport
    (q := fibreProduct.snd (localSystemsMap X v) (σ ≫ localSystemsMap X v) ≫
      σ ≫ localSystemsMap X v)
    (by rw [Category.assoc, hps, frameSystems_snd])
    (ObjectProperty.hom_ext _ (Over.OverMorphism.ext hsq.w)) he he' hsq i
    (hβ.of_isPointwiseEquivalence hi' hc hcs hce)
  refine ⟨Θ, hΘ, hΘβ, fun N => ?_, fun N x => ?_⟩
  · obtain ⟨h, h', hN⟩ := hΘi ((colourPullback (localSystemsMap X (prod.snd BL BL))).obj N)
    obtain ⟨_, h''⟩ := exists_hom_app_eq_eqToHom hi' hc (t := localSystemsMap X (prod.snd BL BL))
      (by rw [Category.assoc, hd₂, Category.comp_id, hes]) N
    rw [h'', eqToHom_map, eqToHom_trans, eqToHom_trans] at hN
    exact ⟨_, hN⟩
  · have hψ : localSystemsMap X (constantFrame v) ≫ localSystemsMap X (fibreProduct.fst v (𝟙 BL)) =
        𝟙 _ := by rw [← localSystemsMap_comp, fibreProduct.lift_fst, localSystemsMap_id]
    have hκ : IsPointwiseEquivalence (localSystemsMap X (constantFrame v)) :=
      _root_.MainEquivalence.isPointwiseEquivalence_localSystemsMap
        isPointwiseEquivalence_constantFrame
    have hr : localSystemsMap X (constantFrame v) ≫ localSystemsMap X (fibreProduct.snd v (𝟙 BL)) =
        localSystemsMap X v :=
      (localSystemsMap_comp X _ _).symm.trans (congrArg (localSystemsMap X) (constantFrame_snd v))
    have hpe' : p ≫ e ≫ localSystemsMap X (prod.fst BL BL) =
        localSystemsMap X (fibreProduct.fst v (𝟙 BL)) ≫ localSystemsMap X v :=
      hpe.trans (localSystemsMap_comp X _ _)
    exact exists_restrictSheafVector_comp_eq hκ hψ hr hp hi' hps hd₁ hpe' (frameSystems_snd v σ)
      rfl frameSystems_fst hΘi N x

end SatakeTheory.MainEquivalence
