import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.FormFamilies
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.FormMaps
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.PowerForms

/-!
# Coefficients of the sections of crystals over a chart

Let maps to a crystal `A` be the maps from a product of a bundle, over the product with a prestack
of parameters `S`, to a sheaf on `S`.  On a power of a curve the bundle is an exterior power, and so
is the crystal `P` whose maps to `A` are the sections over a chart.  If the forms for the single
factors are known from their values at a point, then the sections of `A` are determined by their
coefficients at the point, which are the families spanned by products.

## Main results

* `SatakeTheory.CoarseFunctor.injective_and_range_chartValues`: the coefficients.
-/

universe u

open CategoryTheory MonoidalCategory SSet DerivedGeometry DerivedGeometry.Prestack InfinityCat
  LanglandsSpectral.RankOne Functor.LaxMonoidal Functor.OplaxMonoidal

noncomputable section

namespace SatakeTheory.CoarseFunctor

attribute [local instance] preadditiveColours monoidalPreadditiveColours

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} (F : TensorPullback (ColoursQCoh hm))
  (hF : F.IsStrict)
  (ω : ∀ {X Y : Prestack k} (f : X ⟶ Y), hoPull f ⋙ toColours hm X ≅ toColours hm Y ⋙ F.map f)
  (hω : ∀ {X Y : Prestack k} (f : X ⟶ Y) (K), ∃ e, (ω f).hom.app K = eqToHom e)
  [∀ {X Y : Prestack k} (f : X ⟶ Y), (F.map f).Additive]
  -- the charts
  {S D Q Z SD SZ : Prestack k} {w : Z ⟶ D} {p : SD ⟶ D} {f : SD ⟶ S} {pZ : SZ ⟶ Z} {fZ : SZ ⟶ S}
  {W : SZ ⟶ SD} (hW : W ≫ p = pZ ≫ w) (hW' : W ≫ f = fZ) {c : S ⟶ point k} {o : S ⟶ SZ}
  {y : point k ⟶ Z} {z : point k ⟶ D} (hy : y ≫ w = z) (hc : c ≫ y = o ≫ pZ)
  (hcz : c ≫ z = o ≫ pZ ≫ w) (ι : F.map fZ ⋙ F.map o ≅ 𝟭 _) [NatTrans.IsMonoidal ι.hom]
  (hι : ∀ K, ∃ e, ι.hom.app K = eqToHom e) {r : SD ⟶ Q} {π : Q ⟶ D} (hr : r ≫ π = p)
  {oQ : point k ⟶ Q} (hoQ : oQ ≫ π = z) (hcQ : c ≫ oQ = o ≫ W ≫ r)
  -- the labels
  {n : ℕ} {V : Fin n → Prestack k} {q : ∀ i, SZ ⟶ V i} {r' : ∀ i, V i ⟶ S}
  (hr' : ∀ i, q i ≫ r' i = fZ) {B X : Prestack k} {t : ∀ i, V i ⟶ B} {s : ∀ i, V i ⟶ X}
  {g : point k ⟶ B} {x : point k ⟶ X} (hg : ∀ i, c ≫ g = (o ≫ q i) ≫ t i)
  (hx : ∀ i, c ≫ x = (o ≫ q i) ≫ s i) {O : ColoursQCoh hm B} {C : ColoursQCoh hm X}
  {m : ULift.{u} (Fin n) → (Q ⟶ B)} {τ : Fin n → (D ⟶ X)}
  (hm₁ : ∀ i, (W ≫ r) ≫ m (ULift.up i) = q i ≫ t i) (hτ : ∀ i, (pZ ≫ w) ≫ τ i = q i ≫ s i)
  (hoQ' : ∀ j, oQ ≫ m j = g) (hz : ∀ i, z ≫ τ i = x)
  -- the sheaves
  {Φ : StableHomotopy (isStableCategory_qcoh D) ⥤ StableHomotopy (isStableCategory_qcoh Q)}
  (θ : Φ ⋙ toColours hm Q ≅ (hoPull π ⋙ toColours hm Q) ⋙
    tensorLeft (exteriorPower F m O ((List.finRange n).map ULift.up)))
  {A P : StableHomotopy (isStableCategory_qcoh D)}
  (κ : (toColours hm D).obj P ≅ exteriorPower F τ C (List.finRange n))
  {N : StableHomotopy (isStableCategory_qcoh S)} {e : (hoPull r).obj (Φ.obj A) ⟶ (hoPull f).obj N}
  (he : ∀ Y, Function.Bijective fun g : Y ⟶ A => (hoPull r).map (Φ.map g) ≫ e)
  (hK : ∀ {M} {a : (F.map r).obj (exteriorPower F m O ((List.finRange n).map ULift.up)) ⊗
      (F.map p).obj ((toColours hm D).obj A) ⟶ M},
    (∀ Y, Function.Bijective fun g : Y ⟶ _ => (F.map r).obj (exteriorPower F m O
      ((List.finRange n).map ULift.up)) ◁ (F.map p).map g ≫ a) → ∀ Y,
        Function.Bijective fun g : Y ⟶ (F.map w).obj ((toColours hm D).obj A) =>
          restrictForm F hW a g)
  {N₀ : StableHomotopy (isStableCategory_qcoh (point k))} {ε₀ : (hoPull c).obj N₀ ⟶ N}
  (hε₀ : ∀ Y, Function.Bijective fun g : Y ⟶ N₀ => (hoPull c).map g ≫ ε₀)
  {ρ : (hoPull oQ).obj (Φ.obj A) ⟶ N₀}
  (hρ : Arrow.mk ((hoPull (o ≫ W)).map e) = Arrow.mk ((hoPull c).map ρ ≫ ε₀))
  -- the values
  {U : StableHomotopy (isStableCategory_qcoh (point k))} (i : (toColours hm (point k)).obj U ≅ 𝟙_ _)
  {R : Type*} [CommRing R] (φ : R ≃+* End (𝟙_ (ColoursQCoh hm S))) (α : R →+* End N₀)
  (hα : ∀ r (g : U ⟶ N₀), ε (F.map c) ≫ (F.map c).map i.inv ≫ (ω c).inv.app U ≫
      (toColours hm S).map ((hoPull c).map (g ≫ α r) ≫ ε₀) = φ r ≫ ε (F.map c) ≫
        (F.map c).map i.inv ≫ (ω c).inv.app U ≫ (toColours hm S).map ((hoPull c).map g ≫ ε₀))
  {ν κ' : Type*} {v : ν → (𝟙_ _ ⟶ (F.map g).obj O)} {u : κ' → (𝟙_ _ ⟶ (F.map x).obj C)}
  {E : Fin n → Submodule R (ν × κ' → R)}
  (hE : ∀ i, HasFormValues F (hg i) (hx i) v u φ (E i : Set (ν × κ' → R)))
  (hE' : ∀ i (M : Type (u + 1)) [AddCommGroup M] [Module R M],
    Function.Injective (tensorFamily M (E i).subtype))
  (hN : ∀ ψ : (exteriorProduct (fun i => F.map (q i)) (List.finRange n)).obj
      (fun i => (F.map (t i)).obj O ⊗ (F.map (s i)).obj C) ⟶
        (F.map fZ).obj ((toColours hm S).obj N),
    ∃ (l : ℕ) (φ : Fin l → ∀ i, (F.map (t i)).obj O ⊗ (F.map (s i)).obj C ⟶ 𝟙_ _)
      (x : Fin l → (𝟙_ _ ⟶ (toColours hm S).obj N)), ψ = ∑ j, exteriorForm (fun i =>
        (F.map (q i)).map (φ j i) ≫ η _) (List.finRange n) ≫ ε (F.map fZ) ≫ (F.map fZ).map (x j))

include hF hω hW hW' hy hc hcz hι hr hoQ hcQ hr' hg hx hm₁ hτ hoQ' hz he hK hε₀ hρ hα hE hE' hN

/-- **The coefficients of the sections over a chart** of a power are spanned by products. -/
theorem injective_and_range_chartValues :
    letI := Module.compHom (U ⟶ N₀) α
    let w (h : (hoPull w).obj P ⟶ (hoPull w).obj A) (p : Fin n → ν × κ') : U ⟶ N₀ :=
      (toColours hm (point k)).preimage (i.hom ≫ (exteriorPowerVector F hz (fun i => u (p i).2) ≫
        (F.map z).map κ.inv) ≫ (ω z).inv.app P) ≫ fibreMapOn (hoPullComp hy) h ≫
          (tensorVector (hoPullComp hoQ) (ω oQ) θ (exteriorPowerVector F hoQ'
            fun i => v (p i.down).1)).app A ≫ ρ
    Function.Injective w ∧ Set.range w = tupleSpan (U ⟶ N₀) E := by
  let _ := Module.compHom (U ⟶ N₀) α
  obtain ⟨Ψ, hΨ⟩ := exists_formEquiv F hF ω hω hy hoQ θ (P := P) i hW hW' hc hcz ι hι hr hcQ he hK
    hρ
  obtain ⟨Θ, hΘ⟩ := exists_exteriorPower_tensor_iso F hg hx O C ULift.up (List.finRange n) hm₁ hoQ'
    hcQ hτ hz hcz
  let j := (_ ◁ᵢ (F.map (pZ ≫ w)).mapIso κ) ≪≫ Θ
  let b₀ (g : U ⟶ N₀) : 𝟙_ _ ⟶ (toColours hm S).obj N := ε (F.map c) ≫ (F.map c).map i.inv ≫
    (ω c).inv.app U ≫ (toColours hm S).map ((hoPull c).map g ≫ ε₀)
  have hb₀ : Function.Bijective b₀ := by
    let i₁ := asIso (ε (F.map c) ≫ (F.map c).map i.inv ≫ (ω c).inv.app U)
    have h := (i₁.symm.homFromEquiv.bijective.comp ((Functor.FullyFaithful.ofFullyFaithful
      (toColours hm S)).map_bijective ((hoPull c).obj U) N)).comp (hε₀ U)
    exact (congrArg Function.Bijective (funext fun g => (Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (Category.assoc _ _ _)))).mp h
  let b : (U ⟶ N₀) ≃+ (𝟙_ _ ⟶ (toColours hm S).obj N) :=
    AddEquiv.ofBijective (AddMonoidHom.mk' b₀ fun g g' => by
      simp [b₀, Functor.map_add]) hb₀
  refine injective_and_range_of_forms F ι hr' hg hx φ hE hE' hN b (fun r g => hα r g)
    (Ψ.trans (AddEquiv.mk' j.homFromEquiv fun a a' => Preadditive.comp_add _ _ _ j.inv a a'))
      fun h p => (hΨ h _ _).trans ?_
  rw [← hΘ (fun i => v (p i.down).1) fun i => u (p i).2, moveVector_map, ← vectorMul_whiskerLeft]
  simp only [Category.assoc]
  have h₁ : (F.map o).map (_ ◁ (F.map (pZ ≫ w)).map κ.inv) ≫ (F.map o).map (Ψ h) =
      (F.map o).map Θ.hom ≫ (F.map o).map (j.inv ≫ Ψ h) := by
    rw [← Functor.map_comp, ← Functor.map_comp]
    refine congrArg (F.map o).map ?_
    simp [j]
  exact congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁).trans
    (Category.assoc _ _ _)))

end SatakeTheory.CoarseFunctor

end
