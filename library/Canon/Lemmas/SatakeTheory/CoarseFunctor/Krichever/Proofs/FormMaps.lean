import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.FibreMaps
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.BundleVectors
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.ChartValues
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.PrestackMaps
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.RestrictedForms

/-!
# Maps of crystals over a chart, as forms

Let `A` be a crystal on `D` and `S` a prestack of parameters.  Suppose that maps to `A` are the maps
from a tensor product over `S × D` to a sheaf `N` on `S`, also over charts of `D`.  Then the maps
from the restriction of a crystal `P` to that of `A` over a chart are the forms on a product over
`S` and the chart, with values in `N`.  Their values at a point of the chart are those of the forms.

## Main results

* `SatakeTheory.CoarseFunctor.exists_formEquiv`: the forms of the maps over a chart.
-/

universe u

open CategoryTheory MonoidalCategory SSet DerivedGeometry DerivedGeometry.Prestack InfinityCat
  LanglandsSpectral.RankOne Functor.LaxMonoidal Functor.OplaxMonoidal

noncomputable section

namespace SatakeTheory.CoarseFunctor

section

variable {C D : Type*} [Category* C] [Category* D]

theorem exists_eqToHom_comp {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z} (hf : ∃ e, f = eqToHom e)
    (hg : ∃ e, g = eqToHom e) : ∃ e, f ≫ g = eqToHom e := by
  obtain ⟨e, rfl⟩ := hf
  obtain ⟨e', rfl⟩ := hg
  exact ⟨e.trans e', eqToHom_trans e e'⟩

theorem exists_eqToHom_map (G : C ⥤ D) {X Y : C} {f : X ⟶ Y} (hf : ∃ e, f = eqToHom e) :
    ∃ e, G.map f = eqToHom e := by
  obtain ⟨e, rfl⟩ := hf
  exact ⟨congrArg G.obj e, eqToHom_map G e⟩

end

attribute [local instance] preadditiveColours monoidalPreadditiveColours

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} (F : TensorPullback (ColoursQCoh hm))
  (hF : F.IsStrict)
  (ω : ∀ {X Y : Prestack k} (f : X ⟶ Y), hoPull f ⋙ toColours hm X ≅ toColours hm Y ⋙ F.map f)
  (hω : ∀ {X Y : Prestack k} (f : X ⟶ Y) (K), ∃ e, (ω f).hom.app K = eqToHom e)

include hF hω

/-- Pullbacks of sheaves and of colours along a composite. -/
theorem map_hoPullComp {X Y Z : Prestack k} {f : X ⟶ Y} {g : Y ⟶ Z} {h : X ⟶ Z} (w : f ≫ g = h)
    (K) : (toColours hm X).map ((hoPullComp w).hom.app K) ≫ (ω h).hom.app K =
      (ω f).hom.app ((hoPull g).obj K) ≫ (F.map f).map ((ω g).hom.app K) ≫
        (F.comp w).hom.app ((toColours hm Z).obj K) :=
  app_comp_of_eqToHom (hoPullComp w) (F.comp w) (ω g) (ω f) (ω h) K (exists_hoPullComp_app w K)
    (hF w _) (hω g K) (hω f _) (hω h K)

variable {D Q Z : Prestack k} {w : Z ⟶ D} {y : point k ⟶ Z} {z : point k ⟶ D} (hy : y ≫ w = z)
  {π : Q ⟶ D} {oQ : point k ⟶ Q} (hoQ : oQ ≫ π = z) {V : ColoursQCoh hm Q}
  {Φ : StableHomotopy (isStableCategory_qcoh D) ⥤ StableHomotopy (isStableCategory_qcoh Q)}
  (θ : Φ ⋙ toColours hm Q ≅ (hoPull π ⋙ toColours hm Q) ⋙ tensorLeft V)
  {A P : StableHomotopy (isStableCategory_qcoh D)}
  {U : StableHomotopy (isStableCategory_qcoh (point k))}
  (i : (toColours hm (point k)).obj U ≅ 𝟙_ _)

/-- The value at a point of a map over a chart, in colours. -/
theorem fibreValue_eq (v : (hoPull w).obj P ⟶ (hoPull w).obj A)
    (x : 𝟙_ _ ⟶ (F.map z).obj ((toColours hm D).obj P)) (u : 𝟙_ _ ⟶ (F.map oQ).obj V) :
    i.inv ≫ (toColours hm (point k)).map ((toColours hm (point k)).preimage
        (i.hom ≫ x ≫ (ω z).inv.app P) ≫ fibreMapOn (hoPullComp hy) v ≫
          (tensorVector (hoPullComp hoQ) (ω oQ) θ u).app A) =
      (vectorMul (F.map oQ) u ((x ≫ fibreMapOn (F.comp hy) ((ω w).inv.app P ≫
        (toColours hm Z).map v ≫ (ω w).hom.app A)) ≫ (F.comp hoQ).inv.app _) ≫
          (F.map oQ).map (V ◁ (ω π).inv.app A ≫ θ.inv.app A)) ≫ (ω oQ).inv.app (Φ.obj A) := by
  have h₁ := map_fibreMapOn (hoPullComp hy) (F.comp hy) (ω w) (ω y) (ω z)
    (map_hoPullComp F hF ω hω hy) v
  have h₂ := comp_map_tensorVector (hoPullComp hoQ) (ω oQ) θ u ((x ≫ fibreMapOn (F.comp hy)
    ((ω w).inv.app P ≫ (toColours hm Z).map v ≫ (ω w).hom.app A)) ≫ (ω z).inv.app A)
  have h₃ : (ω z).inv.app A ≫ (toColours hm (point k)).map ((hoPullComp hoQ).inv.app A) ≫
      (ω oQ).hom.app ((hoPull π).obj A) = (F.comp hoQ).inv.app ((toColours hm D).obj A) ≫
        (F.map oQ).map ((ω π).inv.app A) := by
    have h := map_hoPullComp F hF ω hω hoQ A
    rw [← cancel_mono ((F.map oQ).map ((ω π).hom.app A)),
      ← cancel_mono ((F.comp hoQ).hom.app ((toColours hm D).obj A))]
    simp only [Category.assoc]
    rw [← h, ← Functor.map_comp_assoc, ← Functor.map_comp_assoc]
    simp
  rw [(toColours hm _).map_comp, (toColours hm _).map_comp, Functor.map_preimage]
  have h₄ : i.inv ≫ (i.hom ≫ x ≫ (ω z).inv.app P) ≫ (toColours hm (point k)).map
      (fibreMapOn (hoPullComp hy) v) = (x ≫ fibreMapOn (F.comp hy) ((ω w).inv.app P ≫
        (toColours hm Z).map v ≫ (ω w).hom.app A)) ≫ (ω z).inv.app A := by
    simp only [Category.assoc, Iso.inv_hom_id_assoc, h₁]
  refine (congrArg (i.inv ≫ ·) (Category.assoc _ _ _).symm).trans ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) h₄).trans (h₂.trans (congrArg (· ≫ _) ?_))))
  refine Eq.trans ?_ ((congrArg (_ ≫ ·) (Functor.map_comp _ _ _)).trans
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
      (vectorMul_whiskerLeft (G := F.map oQ) _ _ _)))).symm
  refine congrArg (fun a => vectorMul (F.map oQ) u a ≫ _) ?_
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₃).trans (Category.assoc _ _ _).symm)

variable {S SD : Prestack k} {c : S ⟶ point k} {r : SD ⟶ Q} {f : SD ⟶ S}
  {N : StableHomotopy (isStableCategory_qcoh S)}
  {N₀ : StableHomotopy (isStableCategory_qcoh (point k))} {ε₀ : (hoPull c).obj N₀ ⟶ N}

/-- Values at a point, moved to the parameters. -/
theorem pulledValue_eq {o : S ⟶ SD} (hQ : c ≫ oQ = o ≫ r)
    {K : StableHomotopy (isStableCategory_qcoh Q)} {e : (hoPull r).obj K ⟶ (hoPull f).obj N}
    {ρ : (hoPull oQ).obj K ⟶ N₀}
    (hρ : Arrow.mk ((hoPull o).map e) = Arrow.mk ((hoPull c).map ρ ≫ ε₀))
    {g : U ⟶ (hoPull oQ).obj K} {x : 𝟙_ _ ⟶ (F.map oQ).obj ((toColours hm Q).obj K)}
    (hx : i.inv ≫ (toColours hm (point k)).map g = x ≫ (ω oQ).inv.app K)
    {κ : (F.map o).obj ((F.map f).obj ((toColours hm S).obj N)) ⟶ (toColours hm S).obj N}
    (hκ : ∃ e, κ = eqToHom e) :
    ε (F.map c) ≫ (F.map c).map i.inv ≫ (ω c).inv.app U ≫
        (toColours hm S).map ((hoPull c).map (g ≫ ρ) ≫ ε₀) =
      moveVector F hQ rfl x ≫ (F.map o).map ((ω r).inv.app K ≫ (toColours hm SD).map e ≫
        (ω f).hom.app N) ≫ κ := by
  have key : ((F.map c).map ((ω oQ).inv.app K) ≫ (ω c).inv.app _) ≫
      (toColours hm S).map ((hoPull c).map ρ ≫ ε₀) ≫ 𝟙 _ =
        ((F.comp hQ).hom.app _ ≫ (F.comp rfl).inv.app _) ≫ (F.map o).map ((ω r).inv.app K ≫
          (toColours hm SD).map e ≫ (ω f).hom.app N) ≫ κ := by
    have h₁ : Arrow.mk ((ω r).inv.app K ≫ (toColours hm SD).map e ≫ (ω f).hom.app N) =
        Arrow.mk ((toColours hm SD).map e) :=
      arrowMk_comp_eq _ (exists_inv_app_eq (hω r K)) (hω f N)
    have h₂ : Arrow.mk ((toColours hm S).map ((hoPull o).map e)) =
        Arrow.mk ((F.map o).map ((toColours hm SD).map e)) :=
      arrowMk_map_eq_map (ω o) (hω o) e
    have h₃ := (congrArg (toColours hm S).mapArrow.obj hρ.symm).trans
      (h₂.trans (congrArg (F.map o).mapArrow.obj h₁.symm))
    have h₄ : ∃ e, (F.map c).map ((ω oQ).inv.app K) ≫
        (ω c).inv.app ((hoPull oQ).obj K) = eqToHom e :=
      exists_eqToHom_comp (exists_eqToHom_map (F.map c) (exists_inv_app_eq (hω oQ K)))
        (g := (ω c).inv.app ((hoPull oQ).obj K)) (exists_inv_app_eq (hω c ((hoPull oQ).obj K)))
    have h₅ : ∃ e, (F.comp hQ).hom.app ((toColours hm Q).obj K) ≫
        (F.comp (rfl : o ≫ r = _)).inv.app ((toColours hm Q).obj K) = eqToHom e :=
      exists_eqToHom_comp (hF hQ ((toColours hm Q).obj K))
        (exists_inv_app_eq (hF (rfl : o ≫ r = _) ((toColours hm Q).obj K)))
    exact Arrow.mk_injective _ _ ((arrowMk_comp_eq _ h₄ ⟨rfl, rfl⟩).trans
      (h₃.trans (arrowMk_comp_eq _ h₅ hκ).symm))
  have h₁ : (ω c).inv.app U ≫ (toColours hm S).map ((hoPull c).map g) =
      (F.map c).map ((toColours hm (point k)).map g) ≫ (ω c).inv.app ((hoPull oQ).obj K) :=
    ((ω c).inv.naturality g).symm
  have h₂ : (F.map c).map i.inv ≫ (F.map c).map ((toColours hm (point k)).map g) =
      (F.map c).map x ≫ (F.map c).map ((ω oQ).inv.app K) := by
    rw [← Functor.map_comp, hx, Functor.map_comp]
  rw [Category.comp_id, Category.assoc, Category.assoc] at key
  have h₀ : (hoPull c).map (g ≫ ρ) ≫ ε₀ = (hoPull c).map g ≫ (hoPull c).map ρ ≫ ε₀ := by
    rw [Functor.map_comp, Category.assoc]
  rw [h₀, Functor.map_comp, reassoc_of% h₁, reassoc_of% h₂, key]
  simp only [moveVector, Category.assoc]

variable [∀ {X Y : Prestack k} (f : X ⟶ Y), (F.map f).Additive]

/-- **Maps over a chart are forms** on the product with the parameters, with the same values at a
point. -/
theorem exists_formEquiv {SZ : Prestack k} {p : SD ⟶ D} {pZ : SZ ⟶ Z} {fZ : SZ ⟶ S} {W : SZ ⟶ SD}
    (hW : W ≫ p = pZ ≫ w) (hW' : W ≫ f = fZ) {o : S ⟶ SZ} (hc : c ≫ y = o ≫ pZ)
    (hcz : c ≫ z = o ≫ pZ ≫ w) (ι : F.map fZ ⋙ F.map o ≅ 𝟭 _)
    (hι : ∀ K, ∃ e, ι.hom.app K = eqToHom e) (hr : r ≫ π = p) (hcQ : c ≫ oQ = o ≫ W ≫ r)
    {e : (hoPull r).obj (Φ.obj A) ⟶ (hoPull f).obj N}
    (he : ∀ Y, Function.Bijective fun g : Y ⟶ A => (hoPull r).map (Φ.map g) ≫ e)
    (hK : ∀ {M} {a : (F.map r).obj V ⊗ (F.map p).obj ((toColours hm D).obj A) ⟶ M},
      (∀ Y, Function.Bijective fun g : Y ⟶ _ => (F.map r).obj V ◁ (F.map p).map g ≫ a) → ∀ Y,
        Function.Bijective fun g : Y ⟶ (F.map w).obj ((toColours hm D).obj A) =>
          restrictForm F hW a g) {ρ : (hoPull oQ).obj (Φ.obj A) ⟶ N₀}
    (hρ : Arrow.mk ((hoPull (o ≫ W)).map e) = Arrow.mk ((hoPull c).map ρ ≫ ε₀)) :
    ∃ Ψ : ((hoPull w).obj P ⟶ (hoPull w).obj A) ≃+
        ((F.map (W ≫ r)).obj V ⊗ (F.map (pZ ≫ w)).obj ((toColours hm D).obj P) ⟶
          (F.map fZ).obj ((toColours hm S).obj N)),
      ∀ v (x : 𝟙_ _ ⟶ (F.map z).obj ((toColours hm D).obj P)) (u : 𝟙_ _ ⟶ (F.map oQ).obj V),
        ε (F.map c) ≫ (F.map c).map i.inv ≫ (ω c).inv.app U ≫ (toColours hm S).map
            ((hoPull c).map ((toColours hm (point k)).preimage (i.hom ≫ x ≫ (ω z).inv.app P) ≫
              fibreMapOn (hoPullComp hy) v ≫
                (tensorVector (hoPullComp hoQ) (ω oQ) θ u).app A ≫ ρ) ≫ ε₀) =
          vectorMul (F.map o) (moveVector F hcQ rfl u) (moveVector F hcz rfl x) ≫
            (F.map o).map (Ψ v) ≫ ι.hom.app _ := by
  let a := tensorForm F hr (V ◁ (ω π).inv.app A ≫ θ.inv.app A)
    ((ω r).inv.app (Φ.obj A) ≫ (toColours hm SD).map e ≫ (ω f).hom.app N)
  have ha := bijective_tensorForm F hr (ω π) (ω r) θ ((ω f).app N) he
  let E₁ (v : (hoPull w).obj P ⟶ (hoPull w).obj A) :=
    (ω w).inv.app P ≫ (toColours hm Z).map v ≫ (ω w).hom.app A
  let Ψ (v : (hoPull w).obj P ⟶ (hoPull w).obj A) :
      (F.map (W ≫ r)).obj V ⊗ (F.map (pZ ≫ w)).obj ((toColours hm D).obj P) ⟶
          (F.map fZ).obj ((toColours hm S).obj N) :=
    ((F.comp rfl).inv.app V ⊗ₘ (F.comp rfl).inv.app _) ≫ restrictForm F hW a (E₁ v) ≫
      (F.comp hW').hom.app _
  have hΨ : Function.Bijective Ψ :=
    ((((F.comp (rfl : W ≫ r = _)).app V ⊗ᵢ (F.comp (rfl : pZ ≫ w = _)).app _).homCongr
      ((F.comp hW').app _)).bijective.comp (hK ha _)).comp ((((ω w).app P).homCongr
        ((ω w).app A)).bijective.comp ((Functor.FullyFaithful.ofFullyFaithful _).map_bijective _ _))
  have hadd (v v') : Ψ (v + v') = Ψ v + Ψ v' := by
    have h : E₁ (v + v') = E₁ v + E₁ v' := by
      simp [E₁, Functor.map_add]
    have h' : restrictForm F hW a (E₁ (v + v')) =
        restrictForm F hW a (E₁ v) + restrictForm F hW a (E₁ v') :=
      (congrArg (restrictForm F hW a) h).trans (restrictForm_add F hW a _ _)
    refine (congrArg (fun b => _ ≫ b ≫ _) h').trans ?_
    rw [Preadditive.add_comp, Preadditive.comp_add]
  refine ⟨AddEquiv.ofBijective (AddMonoidHom.mk' Ψ hadd) hΨ, fun v x u => ?_⟩
  have hQ : c ≫ oQ = (o ≫ W) ≫ r := hcQ.trans (Category.assoc _ _ _).symm
  have hz : c ≫ z = (o ≫ W) ≫ p := by rw [Category.assoc, hW, hcz]
  have h₂ := pulledValue_eq F hF ω hω i hQ hρ (fibreValue_eq F hF ω hω hy hoQ θ i v x u)
    (κ := (F.comp rfl).inv.app _ ≫ (F.map o).map ((F.comp hW').hom.app _) ≫ ι.hom.app _)
    (exists_eqToHom_comp (exists_inv_app_eq (hF rfl _)) (exists_eqToHom_comp
      (exists_eqToHom_map _ (hF hW' _)) (hι _)))
  have h₃ := vectorMul_tensorForm F hr hoQ hQ hz (V ◁ (ω π).inv.app A ≫ θ.inv.app A)
    ((ω r).inv.app (Φ.obj A) ≫ (toColours hm SD).map e ≫ (ω f).hom.app N) u
      (x ≫ fibreMapOn (F.comp hy) (E₁ v))
  have h₄ := vectorMul_restrictForm F hW hy hc hcz hz a (E₁ v) (moveVector F hQ rfl u) x
  have h₅ := moveVector_comp_inv F (h := hQ) (h' := rfl) (rfl : o ≫ W = _) (rfl : W ≫ r = _)
    (Category.assoc _ _ _).symm u
  rw [moveVector_congr F hQ (Category.assoc _ _ _).symm hcQ rfl] at h₅
  have h₆ : vectorMul (F.map o) (moveVector F hcQ rfl u) (moveVector F hcz rfl x) ≫
      (F.map o).map (Ψ v) ≫ ι.hom.app _ = ((vectorMul (F.map o) (moveVector F hQ rfl u ≫
        (F.comp rfl).inv.app _) (moveVector F hcz rfl x ≫ (F.map o).map ((F.comp rfl).inv.app _))) ≫
          (F.map o).map (restrictForm F hW a (E₁ v))) ≫ (F.map o).map ((F.comp hW').hom.app _) ≫
            ι.hom.app _ := by
    rw [h₅, ← vectorMul_map]
    simp only [Ψ, Functor.map_comp, Category.assoc]
  refine Eq.trans ?_ h₆.symm
  rw [h₄, h₃]
  refine Eq.trans (congrArg (fun g => _ ≫ _ ≫ _ ≫ (toColours hm S).map ((hoPull c).map g ≫ ε₀)) ?_)
    (h₂.trans ((Category.assoc _ _ _).symm.trans (Category.assoc _ _ _).symm))
  simp only [Category.assoc]

end SatakeTheory.CoarseFunctor

end
