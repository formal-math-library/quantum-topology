import Canon.Lemmas.ClassicalLanglands.SchemeTorsor.PulledBackMaps
import Canon.Lemmas.MainEquivalence.Push.Bundles
import Canon.Lemmas.MainEquivalence.Push.Untwist

/-!
# Functions of pushes and maps of lines

Let a cocharacter contract a group `P`, and be central in a quotient `M`. A bundle `V` for `M` whose
push along sections of a line is a fixed bundle `V₀` depends on the line only. So a map of lines
gives a map of the types, and it respects the inverse images of functions on the bundles of type
`V₀` if it respects the sections.

## Main result

* `MainEquivalence.TypePush.exists_hom`: maps of lines and inverse images of functions.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands LanglandsTheory.BunPicard SatakeTheory.MainEquivalence
open AlgebraicGeometry.SchemeTorsor (MapOver)
open scoped MonObj

namespace AlgebraicGeometry.SchemeTorsor

variable {B : Scheme.{u}} {G Z Y Y₀ : Over B} [GrpObj G] [GrpObj Z] {j : Z ⟶ G} [IsMonHom j]

/-- A torsor is determined by its twist and the torsor with which it is twisted. -/
theorem isPullback_of_twist {T : SchemeTorsor G Y} {L : SchemeTorsor Z Y} {W : SchemeTorsor G Y₀}
    {q : Y ⟶ Y₀} {h : (T.prod L).tot ⟶ W.tot} (h₁ : h ≫ W.proj = (T.prod L).proj ≫ q)
    (h₂ : (T.prod L).act ≫ h = lift (fst _ _ ≫ h) (snd _ _ ≫ centralMul j) ≫ W.act) :
    IsPullback h (T.prodSnd L) W.proj (L.proj ≫ q) := by
  refine isPullback_of_equivariant (P := W) (Q := T.pullback L.proj) h ?_ ?_
  · refine h₁.trans ?_
    rw [prod_proj, (T.isPullback_prodFst L).w, Category.assoc]
    rfl
  · have h₃ : lift (fst (T.prod L).tot G) (lift (snd (T.prod L).tot G) 1) ≫ (T.prod L).act ≫ h =
        lift (fst (T.prod L).tot G ≫ h) (snd (T.prod L).tot G) ≫ W.act := by
      rw [h₂, comp_lift_assoc, lift_fst_assoc, lift_snd_assoc, lift_centralMul, MonObj.one_comp,
        mul_one]
    exact (congrArg (· ≫ h) (act_pullback_eq T L)).trans ((Category.assoc _ _ _).trans h₃)

end AlgebraicGeometry.SchemeTorsor

namespace MainEquivalence

variable {k : Type u} [CommRing k]

section Torsors

variable {M Y₀ Y₁ Y₂ : Over (Spec (CommRingCat.of k))} [GrpObj M] {c' : Contraction M}

/-- The cocycle of the push for a trivial contraction. -/
theorem pushCocycle_eq_centralMul (hc' : c'.act = snd _ _) {L : SchemeTorsor (lineUnits k) Y₁}
    (s : SectionOfLine L) (E : SchemeTorsor M Y₁) :
    pushCocycle c' s E = snd _ _ ≫ centralMul c'.cocharacter := by
  rw [pushCocycle, hc', lift_snd, centralMul, MonObj.comp_mul]

variable {L₁ : SchemeTorsor (lineUnits k) Y₁} {L₂ : SchemeTorsor (lineUnits k) Y₂}
  {s₁ : SectionOfLine L₁} {s₂ : SectionOfLine L₂} {V₀ : SchemeTorsor M Y₀} {V₁ : SchemeTorsor M Y₁}
  {V₂ : SchemeTorsor M Y₂} {q₁ : Y₁ ⟶ Y₀} {q₂ : Y₂ ⟶ Y₀} {f : Y₂ ⟶ Y₁}

/-- **The type of a push is natural in the line**, whatever the sections are. -/
theorem exists_mapOver_of_pushMap (hc' : c'.act = snd _ _) (h₁ : PushMap c' s₁ V₁ q₁ V₀)
    (h₂ : PushMap c' s₂ V₂ q₂ V₀) (hf : f ≫ q₁ = q₂) (θ : MapOver f L₂ L₁) :
    ∃ m : MapOver f V₂ V₁, pairs m.isPullback.w θ ≫ h₁.hom = h₂.hom := by
  have := c'.isMonHom
  have h₁' := h₁.act_hom.trans (congrArg (fun κ => lift (fst _ _ ≫ h₁.hom) κ ≫ V₀.act)
    (pushCocycle_eq_centralMul hc' s₁ V₁))
  have h₂' := h₂.act_hom.trans (congrArg (fun κ => lift (fst _ _ ≫ h₂.hom) κ ≫ V₀.act)
    (pushCocycle_eq_centralMul hc' s₂ V₂))
  have H := SchemeTorsor.isPullback_of_twist h₁.hom_proj h₁'
  let ψ : (V₂.prod L₂).tot ⟶ (V₁.prod L₁).tot := H.lift h₂.hom (V₂.prodSnd L₂ ≫ θ.hom) (by
    rw [h₂.hom_proj, ← hf, Category.assoc, reassoc_of% θ.isPullback.w, SchemeTorsor.prod_proj,
      (V₂.isPullback_prodFst L₂).w, Category.assoc])
  have hψ₁ : ψ ≫ h₁.hom = h₂.hom := H.lift_fst _ _ _
  have hψ₂ : ψ ≫ V₁.prodSnd L₁ = V₂.prodSnd L₂ ≫ θ.hom := H.lift_snd _ _ _
  have hψ : (V₂.prod L₂).act ≫ ψ = lift (fst _ _ ≫ ψ) (snd _ _) ≫ (V₁.prod L₁).act := by
    refine H.hom_ext ?_ ?_
    · rw [Category.assoc, hψ₁, h₂', Category.assoc, h₁', comp_lift_assoc]
      simp [hψ₁]
    · rw [Category.assoc, hψ₂, SchemeTorsor.act_prodSnd_assoc, Category.assoc,
        SchemeTorsor.act_prodSnd, θ.act_hom, comp_lift_assoc, comp_lift_assoc]
      simp [hψ₂]
  obtain ⟨m, hm, -⟩ := SchemeTorsor.existsUnique_mapOver_of_equivariant (E := V₂.prod L₂)
    (T := V₂) (F := V₁) (q := f) (κ := snd _ _ ≫ fst M (lineUnits k)) (t := V₂.prodFst L₂)
    (h := ψ ≫ V₁.prodFst L₁) rfl (V₂.act_prodFst L₂)
    (by rw [Category.assoc, (V₁.isPullback_prodFst L₁).w, reassoc_of% hψ₂, θ.isPullback.w,
      SchemeTorsor.prod_proj, (V₂.isPullback_prodFst L₂).w, Category.assoc]) (by
      rw [← Category.assoc, hψ, Category.assoc, SchemeTorsor.act_prodFst, comp_lift_assoc]
      simp)
  refine ⟨m, ?_⟩
  have : pairs m.isPullback.w θ = ψ := (V₁.isPullback_prodFst L₁).hom_ext
    ((pairs_fst _ _).trans hm) ((pairs_snd _ _).trans hψ₂.symm)
  rw [this, hψ₁]

/-- The push of a torsor by a central cocharacter separates the maps to the torsor. -/
theorem PushMap.hom_ext_of_pairs (hc' : c'.act = snd _ _) {Z : Over (Spec (CommRingCat.of k))}
    {K : SchemeTorsor (lineUnits k) Z} {v₁ : Y₁ ⟶ Z} {v₂ : Y₂ ⟶ Z}
    {s : SectionOfLine (K.pullback v₁)} (p : PushMap c' s V₁ q₁ V₀) {f' : Y₂ ⟶ Y₁} (hf : f = f')
    {m : MapOver f V₂ V₁} {m' : MapOver f' V₂ V₁} {l : MapOver f (K.pullback v₂) (K.pullback v₁)}
    {l' : MapOver f' (K.pullback v₂) (K.pullback v₁)}
    (hl : l.hom ≫ K.pullbackFst v₁ = K.pullbackFst v₂)
    (hl' : l'.hom ≫ K.pullbackFst v₁ = K.pullbackFst v₂)
    (h : pairs m.isPullback.w l ≫ p.hom = pairs m'.isPullback.w l' ≫ p.hom) : m.hom = m'.hom := by
  subst hf
  have := c'.isMonHom
  have H := SchemeTorsor.isPullback_of_twist p.hom_proj (p.act_hom.trans
    (congrArg (fun κ => lift (fst _ _ ≫ p.hom) κ ≫ V₀.act) (pushCocycle_eq_centralMul hc' _ _)))
  have e : pairs m.isPullback.w l = pairs m'.isPullback.w l' := by
    refine H.hom_ext h ?_
    rw [pairs_snd, pairs_snd, (K.isPullback_pullbackFst v₁).hom_ext (hl.trans hl'.symm)
      (l.isPullback.w.trans l'.isPullback.w.symm)]
  have h₂ := ((V₂.isPullback_prodFst (K.pullback v₂)).map (Over.forget _)).flip
  have : Flat (V₂.prodFst (K.pullback v₂)).left :=
    MorphismProperty.of_isPullback h₂ (K.pullback v₂).flat
  have : Surjective (V₂.prodFst (K.pullback v₂)).left :=
    MorphismProperty.of_isPullback h₂ (K.pullback v₂).surjective
  have : LocallyOfFinitePresentation (V₂.prodFst (K.pullback v₂)).left :=
    MorphismProperty.of_isPullback h₂ (K.pullback v₂).locallyOfFinitePresentation
  have : Epi (V₂.prodFst (K.pullback v₂)) := Over.epi_of_epi_left _
  rw [← cancel_epi (V₂.prodFst (K.pullback v₂)), ← pairs_fst m.isPullback.w l, e, pairs_fst]

/-- A push along an inverse image of a section is a push along the section. -/
theorem PushMap.exists_hom_comp_eq {P Y Z₀ Z₁ : Over (Spec (CommRingCat.of k))} [GrpObj P]
    {c : Contraction P} {E : SchemeTorsor P Y} {F₀ : SchemeTorsor P Z₀} {q₀ : Y ⟶ Z₀}
    (m : MapOver f V₂ V₁) (θ : MapOver f L₂ L₁) (hθ : θ.hom ≫ s₁.toFun = s₂.toFun) {g : Y ⟶ Y₂}
    {q : Y ⟶ Y₁} (hq : g ≫ f = q) (p : PushMap c (s₂.pullback g) E q₀ F₀) {e₂ : E.tot ⟶ V₂.tot}
    {e₁ : E.tot ⟶ V₁.tot} (he : e₂ ≫ m.hom = e₁)
    {r₂ : (E.prod (L₂.pullback g)).tot ⟶ (V₂.prod L₂).tot}
    (hr₂ : r₂ ≫ V₂.prodFst L₂ = E.prodFst _ ≫ e₂)
    (hr₂' : r₂ ≫ V₂.prodSnd L₂ = E.prodSnd _ ≫ L₂.pullbackFst g)
    {r₁ : (E.prod (L₁.pullback q)).tot ⟶ (V₁.prod L₁).tot}
    (hr₁ : r₁ ≫ V₁.prodFst L₁ = E.prodFst _ ≫ e₁)
    (hr₁' : r₁ ≫ V₁.prodSnd L₁ = E.prodSnd _ ≫ L₁.pullbackFst q) {w₁ : (V₁.prod L₁).tot ⟶ Z₁}
    {w₂ : (V₂.prod L₂).tot ⟶ Z₁} (hw : pairs m.isPullback.w θ ≫ w₁ = w₂) {e₀ : F₀.tot ⟶ Z₁}
    (hp : p.hom ≫ e₀ = r₂ ≫ w₂) :
    ∃ p' : PushMap c (s₁.pullback q) E q₀ F₀, p'.hom ≫ e₀ = r₁ ≫ w₁ := by
  obtain ⟨l, hl⟩ := θ.exists_pullback_comp hq
  have h : pairs (MapOver.idMap E rfl).isPullback.w l ≫ r₂ ≫ pairs m.isPullback.w θ = r₁ := by
    refine pairs_comp_eq _ l (e₁ := e₂ ≫ m.hom) (l₁ := L₂.pullbackFst g ≫ θ.hom) ?_ ?_ hr₁ hr₁'
      ((Category.id_comp _).trans he) hl
    · rw [Category.assoc, pairs_fst, reassoc_of% hr₂]
    · rw [Category.assoc, pairs_snd, reassoc_of% hr₂']
  have hs : l.hom ≫ L₂.pullbackFst g ≫ s₂.toFun = L₁.pullbackFst q ≫ s₁.toFun := by
    rw [← hθ, ← hl, Category.assoc, Category.assoc]
  refine ⟨pushBaseChange (s' := s₁.pullback q) p (MapOver.idMap E rfl) l hs (Category.id_comp q₀),
    (Category.assoc _ _ _).trans ?_⟩
  rw [← h, Category.assoc, Category.assoc, hw, ← hp]

end Torsors

variable {X P M : Over (Spec (CommRingCat.of k))} [GrpObj P] [GrpObj M] {π : P ⟶ M} [IsMonHom π]
  [IsAffineHom P.hom] [Flat P.hom] [LocallyOfFinitePresentation P.hom]
  [IsAffineHom M.hom] [Flat M.hom] [LocallyOfFinitePresentation M.hom]
  {c : Contraction P} {c' : Contraction M} {V₀ V₁ V₂ : BunPoint X M}

omit [IsAffineHom P.hom] [Flat P.hom] [LocallyOfFinitePresentation P.hom] in
/-- The push of a bundle for one line is one for another line. -/
theorem TypePush.exists_push_of_map {t₁ : TypePush c' V₁ V₀} {t₂ : TypePush c' V₂ V₀}
    (m : V₁ ⟶ V₂) (hf : t₁.base ≫ m.map = t₂.base)
    (θ : MapOver (X ◁ (algSpec (.of k)).map m.map.op) t₂.line t₁.line)
    (hθ : θ.hom ≫ t₁.sec.toFun = t₂.sec.toFun)
    (hm : MainEquivalence.pairs m.torsor.isPullback.w θ ≫ t₁.map.hom = t₂.map.hom)
    {E : BundlesOfType X π V₂} {E₀ : BundlesOfType X π V₀} (p : t₂.Push c E E₀) :
    ∃ p' : t₁.Push c ((StructuredArrow.map m).obj E) E₀, p'.base = p.base := by
  let E' : BundlesOfType X π V₁ := (StructuredArrow.map m).obj E
  obtain ⟨p', hp'⟩ := p.map.exists_hom_comp_eq m.torsor θ hθ
    (whiskerLeft_algSpec_comp X m.map E.hom.map) (e₁ := E'.toType) (Category.assoc _ _ _)
    (pairMap_fst E) (pairMap_snd E) (pairMap_fst E') (pairMap_snd E') hm p.hom_toType
  exact ⟨⟨p.base, p.map_comp_base.trans ((congrArg (· ≫ E.hom.map) hf.symm).trans
    (Category.assoc _ _ _)), p', hp'⟩, rfl⟩

/-- **Functions of pushes are natural in the line and its section.** -/
theorem TypePush.exists_hom (hc' : c'.act = snd _ _) (hc : c.IsCompatible c' π)
    (t₁ : TypePush c' V₁ V₀) (t₂ : TypePush c' V₂ V₀) {f : V₁.algebra ⟶ V₂.algebra}
    (hf : t₁.base ≫ f = t₂.base)
    (θ : MapOver (X ◁ (algSpec (.of k)).map f.op) t₂.line t₁.line)
    (hθ : θ.hom ≫ t₁.sec.toFun = t₂.sec.toFun) :
    ∃ m : V₁ ⟶ V₂, m.map = f ∧ ∀ (ψ₀ : ∀ E : BundlesOfType X π V₀, E.right.algebra)
      (ψ₁ : ∀ E : BundlesOfType X π V₁, E.right.algebra)
      (ψ₂ : ∀ E : BundlesOfType X π V₂, E.right.algebra),
      t₁.IsPullbackFunction c ψ₁ ψ₀ → t₂.IsPullbackFunction c ψ₂ ψ₀ →
        ∀ E : BundlesOfType X π V₂, ψ₁ ((StructuredArrow.map m).obj E) = ψ₂ E := by
  have hq : X ◁ (algSpec (.of k)).map f.op ≫ X ◁ (algSpec (.of k)).map t₁.base.op =
      X ◁ (algSpec (.of k)).map t₂.base.op := by
    rw [← hf]
    exact whiskerLeft_algSpec_comp X _ _
  obtain ⟨n, hn⟩ := exists_mapOver_of_pushMap hc' t₁.map t₂.map hq θ
  let m : V₁ ⟶ V₂ := ⟨f, n⟩
  refine ⟨m, rfl, fun ψ₀ ψ₁ ψ₂ h₁ h₂ E => ?_⟩
  obtain ⟨E₀, ⟨p⟩⟩ := exists_push hc t₂ E
  obtain ⟨p', hp'⟩ := exists_push_of_map (t₁ := t₁) m hf θ hθ hn p
  rw [h₁ _ _ p', h₂ _ _ p, hp']

end MainEquivalence

end
