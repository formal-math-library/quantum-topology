import Canon.Lemmas.SatakeTheory.Tori.Characters.SheafMaps
import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.ColourDiagonals
import Canon.Lemmas.SatakeTheory.Tori.Localisation.NewColours
import Canon.Lemmas.SatakeTheory.Tori.Orbit.Proofs.TerminalValues
import Canon.Lemmas.SatakeTheory.Tori.Orbit.ShiftFillers
import Canon.Lemmas.SatakeTheory.Tori.Orbit.SplitSections

/-!
# Sections of colours with equivalent values at constant tuples

A section of colours over the module without labels has values that are quasi-coherent sheaves on
the prestacks spread over the powers of the curve.  Two families of coCartesian sections, whose
values at a single label are naturally equivalent, have equivalent members at an object as soon as
the equivalence at a single label comes at each tuple of labels from exactly one isomorphism of the
values, at a constant tuple, and there are no maps between these values in negative degrees.

## Main results

* `SatakeTheory.exists_vertexIso_of_constantTuple`
-/

universe u w

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat DerivedGeometry DerivedGeometry.Prestack LanglandsStatement AlgebraicGeometry
open LanglandsTheory.RanTuples (Labels)
open SatakeTheory.Tori

noncomputable section

namespace SatakeTheory

/-- Isomorphisms of functors after changes of their values by an equivalence. -/
theorem exists_iso_conjugate {𝓝 𝒬 𝒟 𝒱 : Type*} [Category* 𝓝] [Category* 𝒬] [Category* 𝒟]
    [Category* 𝒱] {F G : 𝓝 ⥤ 𝒬} {E : 𝒬 ⥤ 𝒟} [E.Full] [E.Faithful] {v v' : 𝓝 ⥤ 𝒟} (ε : F ⋙ E ≅ v)
    (ε' : G ⋙ E ≅ v') {P : 𝒟 ⥤ 𝒱} {V : 𝒬 ⥤ 𝒱} (ζ : E ⋙ P ≅ V) (α : v ⋙ P ≅ v' ⋙ P) :
    ∃ φ₀ : F ⋙ V ≅ G ⋙ V, ∀ x,
      ((∀ e e' : F.obj x ⟶ G.obj x, V.map e = V.map e' → e = e') →
        ∀ e e' : v.obj x ⟶ v'.obj x, P.map e = P.map e' → e = e') ∧
      ∀ e : F.obj x ⟶ G.obj x, IsIso e → V.map e = φ₀.hom.app x →
        ∃ e : v.obj x ≅ v'.obj x, P.map e.hom = α.hom.app x := by
  refine ⟨(Functor.isoWhiskerLeft F ζ).symm ≪≫ (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight ε P ≪≫ α ≪≫ (Functor.isoWhiskerRight ε' P).symm ≪≫
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft G ζ, fun x => ⟨fun h e e' he => ?_,
        fun e _ he => ⟨(ε.app x).symm ≪≫ E.mapIso (asIso e) ≪≫ ε'.app x, ?_⟩⟩⟩
  · have key (e : v.obj x ⟶ v'.obj x) :
        V.map (E.preimage (ε.hom.app x ≫ e ≫ ε'.inv.app x)) =
          ζ.inv.app _ ≫ (P.map (ε.hom.app x) ≫ P.map e ≫ P.map (ε'.inv.app x)) ≫ ζ.hom.app _ := by
      have := ζ.hom.naturality (E.preimage (ε.hom.app x ≫ e ≫ ε'.inv.app x))
      simp only [Functor.comp_map, Functor.map_preimage, Functor.map_comp] at this
      rw [this]
      simp
    have := h _ _ ((key e).trans ((congrArg (fun f => ζ.inv.app _ ≫ (P.map (ε.hom.app x) ≫ f ≫
      P.map (ε'.inv.app x)) ≫ ζ.hom.app _) he).trans (key e').symm))
    have := congrArg E.map this
    simpa using this
  · have h := ζ.hom.naturality e
    rw [he] at h
    have h' : P.map (E.map e) = P.map (ε.hom.app x) ≫ α.hom.app x ≫ P.map (ε'.inv.app x) := by
      rw [← cancel_mono (ζ.hom.app (G.obj x))]
      simpa using h
    change P.map (ε.inv.app x ≫ E.map e ≫ ε'.hom.app x) = _
    rw [P.map_comp, P.map_comp, h', Category.assoc, Category.assoc, ← P.map_comp,
      ε'.inv_hom_id_app, P.map_id, ← P.map_comp_assoc, ε.inv_hom_id_app, P.map_id]
    exact (Category.id_comp _).trans (Category.comp_id _)

/-- Values of two families of objects, after transport to one place. -/
theorem exists_iso_conjugate_values {𝓝 𝒱 ι : Type*} [Category* 𝓝] [Category* 𝒱] {𝒬 𝒟 : ι → Type*}
    [∀ b, Category* (𝒬 b)] [∀ b, Category* (𝒟 b)] {t : ι} {F G : ∀ b, 𝓝 ⥤ 𝒬 b} {E : ∀ b, 𝒬 b ⥤ 𝒟 b}
    [∀ b, (E b).IsEquivalence] {v v' : ∀ b, 𝓝 ⥤ 𝒟 b} (hv : ∀ b, Nonempty (F b ⋙ E b ≅ v b))
    (hv' : ∀ b, Nonempty (G b ⋙ E b ≅ v' b)) {T : ∀ b, 𝒟 b ⥤ 𝒟 t} {D : ∀ b, 𝒬 b ⥤ 𝒬 t}
    (hT : ∀ b, Nonempty (E b ⋙ T b ≅ D b ⋙ E t)) (θ : ∀ b, v b ⋙ T b ≅ v t)
    (θ' : ∀ b, v' b ⋙ T b ≅ v' t) (φ : F t ≅ G t) {B : 𝒬 t ⥤ 𝒱} {V : ∀ b, 𝒬 b ⥤ 𝒱}
    (hV : ∀ b, Nonempty (D b ⋙ B ≅ V b)) :
    ∃ (U : 𝒟 t ⥤ 𝒱) (φt : v t ≅ v' t) (φ₀ : ∀ b, F b ⋙ V b ≅ G b ⋙ V b), ∀ x b,
      ((∀ e e' : (F b).obj x ⟶ (G b).obj x, (V b).map e = (V b).map e' → e = e') →
        ∀ e e' : (v b).obj x ⟶ (v' b).obj x, U.map ((T b).map e) = U.map ((T b).map e') → e = e') ∧
      ∀ e : (F b).obj x ⟶ (G b).obj x, IsIso e → (V b).map e = (φ₀ b).hom.app x →
        ∃ e : (v b).obj x ≅ (v' b).obj x, U.map ((T b).map e.hom) ≫ U.map ((θ' b).hom.app x) =
          U.map ((θ b).hom.app x) ≫ (U.mapIso (φt.app x)).hom := by
  let e := (E t).asEquivalence
  let U := e.inverse ⋙ B
  let φt := (hv t).some.symm ≪≫ Functor.isoWhiskerRight φ _ ≪≫ (hv' t).some
  have hζ (b) : Nonempty (E b ⋙ T b ⋙ U ≅ V b) :=
    ⟨Functor.isoWhiskerRight (hT b).some U ≪≫ Functor.isoWhiskerLeft (D b)
      (Functor.isoWhiskerRight e.unitIso.symm B) ≪≫ (hV b).some⟩
  choose φ₀ hφ₀ using fun b => exists_iso_conjugate (P := T b ⋙ U) (hv b).some (hv' b).some
    (hζ b).some (Functor.isoWhiskerRight (θ b ≪≫ φt ≪≫ (θ' b).symm) U)
  refine ⟨U, φt, φ₀, fun x b => ⟨(hφ₀ b x).1, fun f hf hf' => ?_⟩⟩
  obtain ⟨e, he⟩ := (hφ₀ b x).2 f hf hf'
  have he' : U.map ((T b).map e.hom) =
      U.map ((θ b).hom.app x ≫ φt.hom.app x ≫ (θ' b).inv.app x) := he
  refine ⟨e, (congrArg (· ≫ _) he').trans ((U.map_comp _ _).symm.trans
    (Eq.trans (congrArg U.map ?_) (U.map_comp _ _)))⟩
  rw [Category.assoc, Category.assoc, (θ' b).inv_hom_id_app]
  exact congrArg (_ ≫ ·) (Category.comp_id _)

/-- **Sections with equivalent values over a category with a terminal object**, where the values are
described by functors `E b` on categories `𝒬 b` with shifts. -/
theorem exists_vertexIso_of_conjugates {O B : Type w} [Category.{0} O] [Category.{0} B]
    {R S N : SSet.{w}} {r : R ⟶ nerve O} {m : B ⥤ O} {ev : nerve B ⊗ S ⟶ R} {a a' : N ⟶ S} {t : B}
    (ht : IsTerminal t) (hr : IsCoCartesianFibration r) (hS : IsFamilyObject r (nerveMap m) ev)
    [Quasicategory S] [Quasicategory N]
    (ha : ∀ x {b b' : B} (f : b ⟶ b'),
      IsCoCartesianEdge r (ev.app _ ((nerve.edgeMk f).edge, S.σ 0 (a.app _ x))))
    (ha' : ∀ x {b b' : B} (f : b ⟶ b'),
      IsCoCartesianEdge r (ev.app _ ((nerve.edgeMk f).edge, S.σ 0 (a'.app _ x))))
    {v v' : ∀ b, N ⟶ (fibre r (nerveEquiv.symm (m.obj b)) : SSet.{w})}
    (hv : ∀ b, v b ≫ (fibre r _).ι =
      CartesianMonoidalCategory.lift (SSet.const (nerveEquiv.symm b)) a ≫ ev)
    (hv' : ∀ b, v' b ≫ (fibre r _).ι =
      CartesianMonoidalCategory.lift (SSet.const (nerveEquiv.symm b)) a' ≫ ev)
    {T : ∀ b, (fibre r (nerveEquiv.symm (m.obj b)) : SSet.{w}) ⟶
      fibre r (nerveEquiv.symm (m.obj t))}
    (hT : ∀ b, IsAssociatedFunctor r (nerve.edgeMk (m.map (ht.from b))) (T b))
    {𝒬 : B → Type*} [∀ b, Category* (𝒬 b)] [∀ b, HasShift (𝒬 b) ℤ]
    {F G : ∀ b, hoFunctor.obj N ⥤ 𝒬 b}
    {E : ∀ b, 𝒬 b ⥤ hoFunctor.obj (fibre r (nerveEquiv.symm (m.obj b)) : SSet.{w})}
    [∀ b, (E b).IsEquivalence] (hF : ∀ b, Nonempty (F b ⋙ E b ≅ (hoFunctor.map (v b)).toFunctor))
    (hG : ∀ b, Nonempty (G b ⋙ E b ≅ (hoFunctor.map (v' b)).toFunctor)) {D : ∀ b, 𝒬 b ⥤ 𝒬 t}
    (hD : ∀ b, Nonempty (E b ⋙ (hoFunctor.map (T b)).toFunctor ≅ D b ⋙ E t)) (φ : F t ≅ G t)
    {𝒱 : Type*} [Category* 𝒱] {P : 𝒬 t ⥤ 𝒱} {V : ∀ b, 𝒬 b ⥤ 𝒱} (hV : ∀ b, Nonempty (D b ⋙ P ≅ V b))
    (hE : ∀ b {K L : 𝒬 b}, (∀ m : ℤ, m < 0 → Subsingleton (K ⟶ L⟦m⟧)) →
      ∀ {y z}, Nonempty (hoObj y ≅ (E b).obj K) → Nonempty (hoObj z ≅ (E b).obj L) → ∀ (n : ℕ)
        (β : (∂Δ[n + 2] : SSet.{w}) ⟶ SSet.mapSpace (fibre r _ : SSet.{w}) y z),
          ∃ σ : Δ[n + 2] ⟶ SSet.mapSpace (fibre r _ : SSet.{w}) y z, ∂Δ[n + 2].ι ≫ σ = β) :
    ∃ φ₀ : ∀ b, F b ⋙ V b ≅ G b ⋙ V b, ∀ x : N _⦋0⦌, (∀ b, LiftsUniquely (K := (F b).obj (hoObj x))
      (L := (G b).obj (hoObj x)) (V b) ((φ₀ b).hom.app (hoObj x))) →
        S.VertexIso (a.app _ x) (a'.app _ x) := by
  obtain ⟨θ, θ', key⟩ := exists_vertexIso_of_terminal ht hr hS ha ha' hv hv' hT
  obtain ⟨U, φt, φ₀, hφ₀⟩ := exists_iso_conjugate_values hF hG hD θ θ' φ hV
  refine ⟨φ₀, fun x h => key U x (U.mapIso (φt.app (hoObj x)))
    (fun b => (hφ₀ (hoObj x) b).1 (h b).injective) (fun b => ?_) (fun b y hy z hz n β => ?_)⟩
  · obtain ⟨f, hf, hf'⟩ := (h b).exists_isIso
    exact (hφ₀ (hoObj x) b).2 f hf hf'
  · obtain ⟨f, hf, -⟩ := (h b).exists_isIso
    let j := (E b).mapIso (asIso f)
    let e := (hF b).some.app (hoObj x)
    let e' := (hG b).some.app (hoObj x)
    refine hE b (h b).subsingleton ?_ ?_ n β
    · obtain rfl | rfl := hy
      exacts [⟨e.symm⟩, ⟨e'.symm ≪≫ j.symm⟩]
    · obtain rfl | rfl := hz
      exacts [⟨e.symm ≪≫ j⟩, ⟨e'.symm⟩]

/-- The value at a vertex of a family of sections, as a value of all. -/
theorem SectionFamily.lift_const_values {O D : Type w} [Category.{0} O] [Category.{0} D]
    {π : D ⥤ O} {R C K N : SSet.{w}} {r : R ⟶ C} {m : nerve D ⟶ C} {s : (nerve O) _⦋0⦌}
    (j : K ⟶ (fibre (nerveMap π) s : SSet.{w})) (x : K _⦋0⦌)
    (a : N ⟶ (fibre (SectionFamily.proj (nerveMap π) (pullback.snd r m)) s : SSet.{w})) :
    CartesianMonoidalCategory.lift (SSet.const x) a ≫ SectionFamily.values r m j =
      a ≫ SectionFamily.fibreValue (j.app _ x) ≫ (fibre _ _).ι ≫ pullback.fst r m := by
  rw [SectionFamily.values, lift_braiding_hom_assoc, lift_whiskerLeft_assoc, const_comp,
    SectionFamily.fibreValue, Subcomplex.lift_ι_assoc, Category.assoc, comp_lift_assoc,
    Category.comp_id, comp_const]

section Colours

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} {W : Prestack k}

/-- Sheaves on the spread prestack are the colours with new labels. -/
theorem isEquivalence_newColours {m : ℕ} {c : Fin 1 → FactorisationColour.{u + 1}}
    (hc : c = fun _ => .whole m true)
    {E : (Prestack.QCoh (spreadPrestack X W (Labels m)) : SSet.{u + 1}) ⟶
      fibre (representationFamily.proj X W) (nerveEquiv.symm ⟨FinPtd.of 1, c⟩)}
    (hE : E ≫ (fibre _ _).ι = fromSpreadSheaves X W m ≫ (fibre _ _).ι) : IsEquivalence E := by
  subst hc
  obtain rfl : E = fromSpreadSheaves X W m := (cancel_mono (fibre _ _).ι).1 hE
  exact isEquivalence_fromSpreadSheaves X W m

/-- **Transport of the colours with new labels** along a change of these labels is pullback along
the diagonal of the spread prestack. -/
theorem carries_newColours {m n : ℕ} {c c' : Fin 1 → FactorisationColour.{u + 1}}
    (hc : c = fun _ => .whole m true) (hc' : c' = fun _ => .whole n true)
    {f : (⟨FinPtd.of 1, c⟩ : FactorisationOperad.{u + 1}) ⟶ ⟨FinPtd.of 1, c'⟩}
    (hf : positionMap FactorisationOperad.toFinPtd f (0 : Fin 1) = some (0 : Fin 1))
    {φ : Fin (m + 1) → Fin (n + 1)} (hφ : f.label (0 : Fin 1) (0 : Fin 1) hf ≍ φ)
    {E : (Prestack.QCoh (spreadPrestack X W (Labels m)) : SSet.{u + 1}) ⟶
      fibre (representationFamily.proj X W) (nerveEquiv.symm ⟨FinPtd.of 1, c⟩)}
    (hE : E ≫ (fibre _ _).ι = fromSpreadSheaves X W m ≫ (fibre _ _).ι)
    {E' : (Prestack.QCoh (spreadPrestack X W (Labels n)) : SSet.{u + 1}) ⟶
      fibre (representationFamily.proj X W) (nerveEquiv.symm ⟨FinPtd.of 1, c'⟩)}
    (hE' : E' ≫ (fibre _ _).ι = fromSpreadSheaves X W n ≫ (fibre _ _).ι) {K : SSet.{u + 1}}
    {V : K ⟶ (Prestack.QCoh (spreadPrestack X W (Labels.{u} m)) : SSet.{u + 1})}
    {N : K ⟶ (Prestack.QCoh (spreadPrestack X W (Labels.{u} n)) : SSet.{u + 1})}
    (h : AreNaturallyEquivalent
      (V ≫ Prestack.underlyingPullback (spreadDiagonal X W fun i => .up (φ i.down))) N) :
    Carries (representationFamily.proj X W) f (V ≫ E) (N ≫ E') := by
  subst hc hc'
  obtain rfl : E = fromSpreadSheaves X W m := (cancel_mono (fibre _ _).ι).1 hE
  obtain rfl : E' = fromSpreadSheaves X W n := (cancel_mono (fibre _ _).ι).1 hE'
  exact carries_spreadDiagonal (φ := fun i => .up (φ i.down)) hf
    (fun j => congrArg ULift.up (congrFun (eq_of_heq hφ) j)) h

/-- **Discrete mapping spaces** between sheaves without maps into negative shifts. -/
theorem exists_filler_of_sheafValue {S : Prestack k} [iH : HasShift (qcohHo.obj (op S)) ℤ]
    (hψ : letI : HasShift (hoFunctor.obj (Prestack.QCoh S : SSet.{u + 1})) ℤ := iH
      Nonempty (InfinityFoundations.SuspensionIso (Prestack.QCoh S : SSet.{u + 1})
        (shiftFunctor (hoFunctor.obj (Prestack.QCoh S : SSet.{u + 1})) (1 : ℤ))))
    {D : SSet.{u + 1}} {E : (Prestack.QCoh S : SSet.{u + 1}) ⟶ D} (hE : IsEquivalence E)
    {K L : qcohHo.obj (op S)} (h : ∀ m : ℤ, m < 0 → Subsingleton (K ⟶ L⟦m⟧)) {y z : D _⦋0⦌}
    (hy : Nonempty (hoObj y ≅ (sheafValue E).obj K))
    (hz : Nonempty (hoObj z ≅ (sheafValue E).obj L)) (n : ℕ)
    (β : (∂Δ[n + 2] : SSet.{u + 1}) ⟶ D.mapSpace y z) :
    ∃ σ : Δ[n + 2] ⟶ D.mapSpace y z, ∂Δ[n + 2].ι ≫ σ = β :=
  let _ : HasShift (hoFunctor.obj (Prestack.QCoh S : SSet.{u + 1})) ℤ := iH
  exists_filler_mapSpace_of_shift (isStableCategory_qcoh _) hE hψ.some h hy hz n β

variable (X W) in
/-- **Sections of colours with equivalent values at constant tuples.** -/
theorem exists_vertexIso_of_constantTuple [iH : ∀ T : Prestack k, HasShift (qcohHo.obj (op T)) ℤ]
    (hψ : ∀ T : Prestack k,
      letI : HasShift (hoFunctor.obj (Prestack.QCoh T : SSet.{u + 1})) ℤ := iH T
      Nonempty (InfinityFoundations.SuspensionIso (Prestack.QCoh T : SSet.{u + 1})
        (shiftFunctor (hoFunctor.obj (Prestack.QCoh T : SSet.{u + 1})) (1 : ℤ))))
    {S : Prestack k}
    {a a' : (Prestack.QCoh S : SSet.{u + 1}) ⟶
      colourSectionsOver (representationFamily.proj X W) (PlainOperator.moduleObject 0)}
    (ha : ∀ x {b b' : NewLabels.{u + 1} 0} (f : b ⟶ b'),
      IsCoCartesianEdge (representationFamily.proj X W) ((colourSectionValues _ _).app _
        ((nerve.edgeMk f).edge, (colourSectionsOver _ _).σ 0 (a.app _ x))))
    (ha' : ∀ x {b b' : NewLabels.{u + 1} 0} (f : b ⟶ b'),
      IsCoCartesianEdge (representationFamily.proj X W) ((colourSectionValues _ _).app _
        ((nerve.edgeMk f).edge, (colourSectionsOver _ _).σ 0 (a'.app _ x))))
    {E : ∀ b : NewLabels.{u + 1} 0,
      (Prestack.QCoh (spreadPrestack X W (Labels b.card)) : SSet.{u + 1}) ⟶
        fibre (pullback.snd (representationFamily.proj X W) (nerveMap LabelledOperator.colours))
          ((fibre _ _).ι.app _ ((NewLabels.toFibre _).app _ (nerveEquiv.symm b)))}
    (hE : ∀ b, E b ≫ (fibre _ _).ι ≫ pullback.fst _ _ =
      fromSpreadSheaves X W b.card ≫ (fibre _ _).ι)
    {F G : ∀ b : NewLabels.{u + 1} 0, (Prestack.QCoh S : SSet.{u + 1}) ⟶
      (Prestack.QCoh (spreadPrestack X W (Labels b.card)) : SSet.{u + 1})}
    (hF : ∀ b, AreNaturallyEquivalent (F b ≫ E b) (a ≫ SectionFamily.fibreValue _))
    (hG : ∀ b, AreNaturallyEquivalent (G b ≫ E b) (a' ≫ SectionFamily.fibreValue _))
    (φ : sheafMap (F ⟨0, fun _ => 0⟩) ≅ sheafMap (G ⟨0, fun _ => 0⟩))
    {B₀ : Prestack k} (β : B₀ ⟶ spreadPrestack X W (Labels.{u} 0)) :
    ∃ φ₀ : ∀ b : NewLabels.{u + 1} 0,
      sheafMap (F b) ⋙ sheafPullback (β ≫ spreadDiagonal X W fun _ : Labels.{u} b.card => default) ≅
      sheafMap (G b) ⋙ sheafPullback (β ≫ spreadDiagonal X W fun _ : Labels.{u} b.card => default),
      ∀ x : (Prestack.QCoh S : SSet.{u + 1}) _⦋0⦌, (∀ b : NewLabels.{u + 1} 0,
        LiftsUniquely (K := (sheafMap (F b)).obj (hoObj x)) (L := (sheafMap (G b)).obj (hoObj x))
          (sheafPullback (β ≫ spreadDiagonal X W fun _ : Labels.{u} b.card => default))
          ((φ₀ b).hom.app (hoObj x))) →
        (colourSectionsOver _ _).VertexIso (a.app _ x) (a'.app _ x) := by
  let r := representationFamily.proj X W
  let X₀ := PlainOperator.moduleObject.{u + 1} 0
  let m : NewLabels.{u + 1} 0 ⥤ FactorisationOperad.{u + 1} :=
    NewLabels.over X₀ ⋙ LabelledOperator.colours
  have hr : IsCoCartesianFibration r :=
    LanglandsSpectral.isCoCartesianFibration_representationFamily X W
  have := hr.1
  have := quasicategory_colourSectionsOver hr X₀
  have hS : IsFamilyObject r (nerveMap m) (colourSectionValues r X₀) :=
    SectionFamily.isFamilyObject_values (m := nerveMap LabelledOperator.colours) hr
      (NewLabels.toFibre X₀)
  choose c hc using fun b : NewLabels.{u + 1} 0 => exists_fibre_iso_of_isPullback
    (IsPullback.of_hasPullback r (nerveMap LabelledOperator.colours.{u + 1}))
    (s := (fibre _ _).ι.app _ ((NewLabels.toFibre X₀).app _ (nerveEquiv.symm b)))
    (v := nerveEquiv.symm (m.obj b)) (ComposableArrows.ext₀ rfl)
  let N : SSet.{u + 1} := Prestack.QCoh S
  have : Quasicategory N := quasicategory_qcoh S
  have hv (a : N ⟶ colourSectionsOver r X₀) (b : NewLabels.{u + 1} 0) :
      (a ≫ SectionFamily.fibreValue _ ≫ (c b).hom) ≫ (fibre r _).ι =
        CartesianMonoidalCategory.lift (SSet.const (nerveEquiv.symm b)) a ≫
          colourSectionValues r X₀ := by
    refine Eq.trans ?_ (SectionFamily.lift_const_values (NewLabels.toFibre X₀) _ a).symm
    refine (Category.assoc _ _ _).trans (congrArg (a ≫ ·) ((Category.assoc _ _ _).trans ?_))
    exact congrArg (SectionFamily.fibreValue _ ≫ ·) (hc b)
  choose T hT using fun b : NewLabels.{u + 1} 0 =>
    hr.exists_isAssociatedFunctor (nerve.edgeMk (m.map (NewLabels.isTerminal.from b)))
  obtain ⟨θ, θ', key⟩ := exists_vertexIso_of_terminal.{u + 1, u + 1, u + 1}
    NewLabels.isTerminal hr hS ha ha' (hv a) (hv a') hT
  let t : NewLabels.{u + 1} 0 := ⟨0, fun _ => 0⟩
  let E' (b : NewLabels.{u + 1} 0) := E b ≫ (c b).hom
  have hE' (b : NewLabels.{u + 1} 0) : E' b ≫ (fibre r _).ι =
      fromSpreadSheaves X W b.card ≫ (fibre r _).ι :=
    (Category.assoc _ _ _).trans ((congrArg (E b ≫ ·) (hc b)).trans (hE b))
  have hcol (b : NewLabels.{u + 1} 0) : (m.obj b).colour = fun _ => .whole b.card true :=
    funext fun i => by fin_cases i; rfl
  have hEe (b : NewLabels.{u + 1} 0) : IsEquivalence (E' b) :=
    isEquivalence_newColours (hcol b) (hE' b)
  have hT' (b : NewLabels.{u + 1} 0) : AreNaturallyEquivalent (E' b ≫ T b)
      (underlyingPullback (spreadDiagonal X W fun _ : Labels.{u} b.card => default) ≫ E' t) := by
    refine Carries.unique hr (carries_comp (hT b) (E' b)) ?_
    have := carries_newColours (X := X) (W := W) (f := m.map (NewLabels.isTerminal.from b))
      (φ := fun _ => 0) (V := 𝟙 _) (hcol b) (hcol t) rfl HEq.rfl (hE' b) (hE' t)
        ((congrArg (AreNaturallyEquivalent · _) (Category.id_comp _)).mpr
          (areNaturallyEquivalent_refl _))
    exact (congrArg (Carries r _ · _) (Category.id_comp (E' b))).mp this
  have := fun b => (hEe b).1
  have := fun b => (hEe b).2.1
  have := fun b => isEquivalence_sheafValue (hEe b)
  have hval (a : N ⟶ colourSectionsOver r X₀) {F : ∀ b : NewLabels.{u + 1} 0,
      N ⟶ (Prestack.QCoh (spreadPrestack X W (Labels b.card)) : SSet.{u + 1})}
      (hF : ∀ b, AreNaturallyEquivalent (F b ≫ E b) (a ≫ SectionFamily.fibreValue _))
      (b : NewLabels.{u + 1} 0) :=
    nonempty_sheafMap_comp_iso (F := F b) (E := E' b)
      (v := a ≫ SectionFamily.fibreValue _ ≫ (c b).hom) <| by
        have h := (hF b).comp_right (c b).hom
        rwa [Category.assoc, Category.assoc] at h
  exact exists_vertexIso_of_conjugates NewLabels.isTerminal hr hS ha ha' (hv a) (hv a') hT
    (hval a hF) (hval a' hG) (fun b => nonempty_sheafValue_comp_iso (hT' b)) φ
    (P := sheafPullback β) (fun b => ⟨eqToIso (sheafPullback_comp _ _).symm⟩)
    fun b _ _ h _ _ hy hz => exists_filler_of_sheafValue (hψ _) (hEe b) h hy hz

end Colours

end SatakeTheory

end
