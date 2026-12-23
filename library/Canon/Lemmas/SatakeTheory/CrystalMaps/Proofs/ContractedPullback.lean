import Canon.Lemmas.SatakeTheory.CrystalMaps.ArrowHomotopies
import Canon.Lemmas.SatakeTheory.Existence.Rigidity.Proofs.LineInvariance

/-!
# Pullback to an algebra that contracts to another one

Crystals do not see an affine line over any prestack, so the two ends of a homotopy over the line
agree on maps between sheaves pulled back from the base.  If an algebra `B` retracts to `B'` along
a homotopy, pullback to the products with `Spec B` is bijective on the maps between two sheaves as
soon as pullback to the products with `Spec B'` is.

## Main results

* `SatakeTheory.bijective_sheafPullback_of_contraction`.
-/

noncomputable section

universe u

open CategoryTheory Opposite AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack

namespace SatakeTheory

variable {k : Type u} [Field k]

variable (k) in
/-- De Rham prestacks of affine schemes. -/
abbrev affineDeRham : (CommAlgCat.{u} k)ᵒᵖ ⥤ Prestack k :=
  algSpec (CommRingCat.of k) ⋙ Scheme.schemePoints (CommRingCat.of k) ⋙ functorDeRham k

variable [CharZero k]

/-- **Contractions and pullback from the base.** -/
theorem bijective_sheafPullback_of_contraction (W : Prestack k) {B B' : CommAlgCat.{u} k}
    (j : B' ⟶ B) (r : B ⟶ B') (h : B ⟶ CommAlgCat.of k (Polynomial B))
    (h₁ : h ≫ CommAlgCat.ofHom ((Polynomial.aeval (1 : B)).restrictScalars k) = 𝟙 B)
    (h₀ : h ≫ CommAlgCat.ofHom ((Polynomial.aeval (0 : B)).restrictScalars k) = r ≫ j)
    {M N : qcohHo.obj (op W)}
    (hB' : Function.Bijective
      ((sheafPullback (prod.fst W ((affineDeRham k).obj (op B')))).map : (M ⟶ N) → _)) :
    Function.Bijective
      ((sheafPullback (prod.fst W ((affineDeRham k).obj (op B)))).map : (M ⟶ N) → _) := by
  let D := affineDeRham k
  let L := D.obj (op (CommAlgCat.of k (MvPolynomial (Fin 1) k)))
  let V := prod W (D.obj (op B))
  let p := prod.fst W (D.obj (op B))
  let p' := prod.fst W (D.obj (op B'))
  -- the line over `B`
  obtain ⟨c, _, hc⟩ : ∃ c : D.obj (op (CommAlgCat.of k (Polynomial B))) ⟶ prod (D.obj (op B)) L,
      IsIso c ∧ c ≫ prod.fst _ _ = D.map (CommAlgCat.ofHom
        (IsScalarTower.toAlgHom k B (Polynomial B))).op := by
    have hα := isIso_lift_schemePoints B
    set α := FunctorToTypes.prod.lift ((Scheme.schemePoints (CommRingCat.of k)).map _) _
    obtain ⟨c, _, hc, -⟩ := LanglandsSpectral.exists_iso_functorDeRham_prod
      ((Scheme.schemePoints (CommRingCat.of k)).obj ((algSpec (CommRingCat.of k)).obj (op B)))
      ((Scheme.schemePoints (CommRingCat.of k)).obj ((algSpec (CommRingCat.of k)).obj
        (op (CommAlgCat.of k (MvPolynomial (Fin 1) k)))))
    exact ⟨(functorDeRham k).map α ≫ c, inferInstance, (Category.assoc _ _ _).trans
      ((congrArg ((functorDeRham k).map α ≫ ·) hc).trans ((functorDeRham k).map_comp α _).symm)⟩
  -- evaluation at a point of the line, and the homotopy
  let ev (b : B) : D.obj (op B) ⟶ D.obj (op (CommAlgCat.of k (Polynomial B))) :=
    D.map (CommAlgCat.ofHom ((Polynomial.aeval b).restrictScalars k)).op
  let ι (b : B) : V ⟶ prod V L := prod.lift (𝟙 V) (prod.snd _ _ ≫ ev b ≫ c ≫ prod.snd _ _)
  let η : prod V L ⟶ V := prod.lift (prod.fst V L ≫ p)
    (prod.lift (prod.fst V L ≫ prod.snd _ _) (prod.snd V L) ≫ inv c ≫ D.map h.op)
  have hev (b : B) : ev b ≫ c ≫ prod.fst _ _ = 𝟙 _ := by
    rw [hc, ← D.map_comp, ← op_comp]
    exact (congrArg (fun f : B ⟶ B => D.map f.op) (CommAlgCat.hom_ext (AlgHom.ext fun x =>
      Polynomial.aeval_C b x))).trans (D.map_id _)
  have hι₀ (b : B) : ι b ≫ prod.fst V L = 𝟙 V := prod.lift_fst _ _
  have hι (b : B) : ι b ≫ η = prod.map (𝟙 W) (ev b ≫ D.map h.op) := by
    have h' : ι b ≫ prod.lift (prod.fst V L ≫ prod.snd _ _) (prod.snd V L) =
        prod.snd _ _ ≫ ev b ≫ c := prod.hom_ext
      (by rw [Category.assoc, prod.lift_fst, reassoc_of% hι₀ b, Category.assoc, Category.assoc, hev,
        Category.comp_id])
      (by rw [Category.assoc, prod.lift_snd, prod.lift_snd, Category.assoc, Category.assoc])
    refine prod.hom_ext ?_ ?_
    · rw [Category.assoc, prod.lift_fst, reassoc_of% hι₀ b, prod.map_fst, Category.comp_id]
    · rw [Category.assoc, prod.lift_snd, reassoc_of% h', IsIso.hom_inv_id_assoc, prod.map_snd]
  let σ : prod W (D.obj (op B')) ⟶ V := prod.map (𝟙 W) (D.map r.op)
  let τ : V ⟶ prod W (D.obj (op B')) := prod.map (𝟙 W) (D.map j.op)
  have hσ : σ ≫ p = p' := (prod.map_fst _ _).trans (Category.comp_id _)
  have hτ : τ ≫ p' = p := (prod.map_fst _ _).trans (Category.comp_id _)
  have hι₁ : ι 1 ≫ η = 𝟙 V := by
    rw [hι, ← D.map_comp, ← op_comp, h₁, op_id, D.map_id, prod.map_id_id]
  have hι₀' : ι 0 ≫ η = τ ≫ σ := by
    rw [hι, ← D.map_comp, ← op_comp, h₀, op_comp, D.map_comp, prod.map_id_comp]
  have hη : η ≫ p = prod.fst V L ≫ p := prod.lift_fst _ _
  -- the two ends of the homotopy on maps between sheaves pulled back from `W`
  have : (sheafPullback (toPoint L)).Full :=
    (full_and_faithful_sheafPullback_toPoint_line (k := k)).1
  have : (sheafPullback (toPoint L)).Faithful :=
    (full_and_faithful_sheafPullback_toPoint_line (k := k)).2
  obtain ⟨_, -⟩ := LanglandsSpectral.full_and_faithful_sheafPullback_prodFst V L
  have hobj {X Y Z : Prestack k} {a : X ⟶ Y} {b : Y ⟶ Z} {c : X ⟶ Z} (e : a ≫ b = c) :
      sheafPullback b ⋙ sheafPullback a = sheafPullback c := by rw [← e, sheafPullback_comp]
  have hends (f : (sheafPullback p).obj M ⟶ (sheafPullback p).obj N) :
      Arrow.mk ((sheafPullback (τ ≫ σ)).map f) = Arrow.mk f := by
    have h := arrowMk_map_eq_of_homotopy (R := sheafPullback (prod.fst V L)) (H := sheafPullback η)
      ((hobj (hι₀ 0)).trans (sheafPullback_id V)) ((hobj (hι₀ 1)).trans (sheafPullback_id V))
      ((hobj hι₁).trans (sheafPullback_id V))
      (congrArg (·.obj M) ((hobj hη).trans (hobj rfl).symm))
      (congrArg (·.obj N) ((hobj hη).trans (hobj rfl).symm)) f
    exact (arrowMk_map_of_eq (hobj hι₀').symm f).trans h
  refine ⟨fun a b hab => hB'.1 (Arrow.mk_injective _ _ ?_), fun f => ?_⟩
  · exact (arrowMk_map_of_eq (hobj hσ).symm a).trans ((congrArg (fun f => Arrow.mk
      ((sheafPullback σ).map f)) hab).trans (arrowMk_map_of_eq (hobj hσ) b))
  · obtain ⟨g, hg⟩ := exists_arrowMk_map_eq (sheafPullback p') hB'.2 (congrArg (·.obj M) (hobj hσ))
      (congrArg (·.obj N) (hobj hσ)) ((sheafPullback σ).map f)
    exact ⟨g, Arrow.mk_injective _ _ ((arrowMk_map_of_eq (hobj hτ).symm g).trans
      ((arrowMk_map_congr (sheafPullback τ) hg).trans ((arrowMk_map_of_eq (hobj rfl) f).trans
        (hends f))))⟩

end SatakeTheory

end
