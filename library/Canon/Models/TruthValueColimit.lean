import Canon.AlgebraicTopology.Quasicategory.GeometricRealization.Sanity
import Canon.Lemmas.InfinityCat.CoCartesianInitialExtension
import Canon.Lemmas.InfinityCat.HomInitialStronglyInitial
import Canon.Lemmas.InfinityCat.KanNerveIntervalColimit
import Canon.Lemmas.InfinityCat.StronglyInitialExtension
import Canon.Lemmas.InfinityCat.StronglyInitialInvariant
import Canon.Models.PresheafTruthValues

/-!
# A colimit of truth values in the ∞-category of spaces

A diagram in the ∞-category of spaces that is the point on the nerve of a category with an initial
object, embedded upwards closed in the shape, and empty at the other vertices has the point as
colimit: cocones under the constant part extend from the initial object, and the rest of a cocone
starts at empty spaces, which are initial.

## Main results

* `SSet.TruthValues.isColimitCocone_of_upwardClosed`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite Limits InfinityCat KanNerveConstColimit

noncomputable section

namespace SSet.TruthValues

/-- The empty space is strongly initial among spaces. -/
theorem isStronglyInitial_emptyV : IsStronglyInitial (emptyV.{u} : kanComplexNerve.{u} _⦋0⦌) := by
  have : kanComplexNerve.{u}.Quasicategory := CoherentNerve.quasicategory_simplicialNerve
  let A : Kan.{u} := GeometricRealizationSanity.emptyKan.{u}
  have hA : ∀ n, IsEmpty (A.obj.obj n) := fun n => ⟨fun x => x.2⟩
  have hE : ∀ n, IsEmpty (emptyK.{u}.obj.obj n) := fun n => inferInstanceAs (IsEmpty PEmpty)
  let f : A ⟶ emptyK.{u} := ObjectProperty.homMk
    { app := fun n => ↾fun x => (hA n).elim x
      naturality := fun n _ _ => by ext x; exact (hA n).elim x }
  let g : emptyK.{u} ⟶ A := ObjectProperty.homMk
    { app := fun n => ↾fun x => (hE n).elim x
      naturality := fun n _ _ => by ext x; exact (hE n).elim x }
  have hfg : f ≫ g = 𝟙 A :=
    ObjectProperty.hom_ext _ (by ext n x; exact (hA n).elim x)
  have hgf : g ≫ f = 𝟙 emptyK.{u} :=
    ObjectProperty.hom_ext _ (by ext n x; exact (hE n).elim x)
  let I : (nerve.edgeMk f).InvStruct :=
    { inv := nerve.edgeMk g
      homInvId := Classical.choice (by
        rw [← nerve.edgeMk_id]
        exact (nerve.nonempty_compStruct_iff _ _ _).2 hfg)
      invHomId := Classical.choice (by
        rw [← nerve.edgeMk_id]
        exact (nerve.nonempty_compStruct_iff _ _ _).2 hgf) }
  exact (isStronglyInitial_of_isHomInitial
    GeometricRealizationSanity.isHomInitial_emptyVertex).of_invStruct
      (I.map (CoherentNerve.ofNerve (C := Kan.{u})))

variable {P : Type (u + 1)} [Category.{0} P] {x₀ : P} {K : SSet.{u + 1}}

/-- A cocone with apex the point on a diagram that is the point on an upwards closed copy of a
nerve with an initial object and empty elsewhere is a colimit cocone. -/
theorem isColimitCocone_of_upwardClosed (h₀P : IsInitial x₀) (i : nerve P ⟶ K) [Mono i]
    (hup : ∀ (n : ℕ) (s : K _⦋n⦌),
      K.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op s ∈ (Subcomplex.range i).obj (op ⦋0⦌) →
        s ∈ (Subcomplex.range i).obj (op ⦋n⦌))
    (h : K ⊗ Δ[1] ⟶ kanComplexNerve.{u})
    (h1 : ι₁ ≫ h = SSet.const kanComplexNerve.point.{u})
    (hin : ∀ z : (nerve P) _⦋0⦌,
      (ι₀ ≫ h).app _ (i.app _ z) = kanComplexNerve.point.{u})
    (hout : ∀ k : K _⦋0⦌, k ∉ (Subcomplex.range i).obj (op ⦋0⦌) →
      (ι₀ ≫ h).app _ k = emptyV.{u}) :
    InfinityCat.IsColimitCocone h kanComplexNerve.point.{u} := by
  refine ⟨h1, fun m σ hσ => ?_⟩
  obtain ⟨G, v, h₀, h₁, rfl⟩ := altSlice.exists_lift_eq σ
  let pt' : kanComplexNerve.{u} _⦋0⦌ := kanComplexNerve.point.{u}
  let c : (Δ[0] : SSet.{u + 1}) ⟶ K := SSet.const (i.app _ (nerveEquiv.symm x₀))
  let p₀ : (Δ[0] : SSet.{u + 1}) ⟶ kanComplexNerve.{u} :=
    ι₀ ≫ (SSet.const pt' : (Δ[0] : SSet.{u + 1}) ⊗ Δ[1] ⟶ kanComplexNerve.{u})
  have hcp : c ≫ ι₀ ≫ h = p₀ := by
    refine PointComma.hom_eq_of_forall_eq_point (fun a => ?_) fun a => ?_
    · change (ι₀ ≫ h).app _ (c.app _ a) = _
      rw [show c.app _ a = _ from InfinityCat.const_app_vertex _ a]
      exact hin _
    · exact InfinityCat.const_app_vertex (X := (Δ[0] : SSet.{u + 1})) _ a
  have hch : c ▷ Δ[1] ≫ h =
      (SSet.const pt' : (Δ[0] : SSet.{u + 1}) ⊗ Δ[1] ⟶ kanComplexNerve.{u}) := by
    refine PointComma.hom_eq_of_forall_eq_point (fun a => ?_) fun a =>
      InfinityCat.const_app_vertex _ a
    obtain ⟨a, t⟩ := a
    obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
    fin_cases j
    · refine Eq.trans ?_ ((congrArg (fun φ : (Δ[0] : SSet.{u + 1}) ⟶ kanComplexNerve.{u} =>
        φ.app _ a) hcp).trans (InfinityCat.const_app_vertex (X := (Δ[0] : SSet.{u + 1})) _ a))
      exact congrArg (h.app _) (Prod.ext rfl
        (InfinityCat.const_app_vertex (X := K) _ (c.app _ a)).symm)
    · refine Eq.trans ?_ ((congrArg (fun φ : K ⟶ kanComplexNerve.{u} => φ.app _ (c.app _ a))
        h1).trans (InfinityCat.const_app_vertex (X := K) _ _))
      exact congrArg (h.app _) (Prod.ext rfl
        (InfinityCat.const_app_vertex (X := K) _ (c.app _ a)).symm)
  -- the leg at the initial object
  obtain ⟨hxd, hd⟩ := isColimitCocone_const.{u} (K := (Δ[0] : SSet.{u + 1}))
    stdSimplex.isTerminalObj₀ (kanComplexNerve.point.{u}.obj ⟨⟨0⟩⟩)
  have hpt : CoherentNerve.vertexOf (kanComplexNerve.point.{u}.obj ⟨⟨0⟩⟩) = pt' := (eq_vertexOf _).symm
  let σ₀ : (∂Δ[m + 1] : SSet.{u + 1}) ⟶ altSlice (ι₀ ≫ (SSet.const (CoherentNerve.vertexOf
      (kanComplexNerve.point.{u}.obj ⟨⟨0⟩⟩)) :
      (Δ[0] : SSet.{u + 1}) ⊗ Δ[1] ⟶ kanComplexNerve.{u})) :=
    altSlice.lift (((c ▷ _) ▷ Δ[1]) ≫ G) v
      (by rw [ι₀_comp_assoc, h₀, whiskerRight_fst_assoc, hpt]; exact congrArg _ hcp)
      (by rw [ι₁_comp_assoc, h₁, whiskerRight_snd_assoc])
  obtain ⟨τ, hτ⟩ := hd m σ₀ (by
    refine altSlice.obj_ext ?_ ?_
    · have hv := congrArg (fun s => s.1.1) hσ
      change (K ◁ SSet.yonedaEquiv.symm (boundaryVertex m 0)) ▷ Δ[1] ≫ G =
        (fst K Δ[0] ▷ Δ[1]) ≫ h at hv
      change ((Δ[0] : SSet.{u + 1}) ◁ SSet.yonedaEquiv.symm (boundaryVertex m 0)) ▷ Δ[1] ≫
        (c ▷ _) ▷ Δ[1] ≫ G = (fst _ _ ▷ Δ[1]) ≫ SSet.const _
      rw [← MonoidalCategory.comp_whiskerRight_assoc, whisker_exchange,
        MonoidalCategory.comp_whiskerRight_assoc, hv, ← MonoidalCategory.comp_whiskerRight_assoc,
        whiskerRight_fst, MonoidalCategory.comp_whiskerRight_assoc, hch, hpt]
    · refine (congrArg (fun s => s.1.2) hσ).trans ?_
      exact congrArg SSet.const hpt.symm)
  obtain ⟨G₀, w, e₀, e₁, rfl⟩ := altSlice.exists_lift_eq τ
  rw [altSlice.comp_lift] at hτ
  obtain ⟨hG₀, hw⟩ := altSlice.eq_of_lift_eq hτ
  -- what is given on the shape
  let S : (Δ[m + 1] : SSet.{u + 1}).Subcomplex := ∂Δ[m + 1]
  let U : ((Δ[m + 1] : SSet.{u + 1}) ⊗ Δ[1]).Subcomplex :=
    S.unionProd (∂Δ[1] : (Δ[1] : SSet.{u + 1}).Subcomplex)
  let g₀ : (Δ[m + 1] : SSet.{u + 1}) ⟶ (ihom K).obj kanComplexNerve.{u} :=
    curry (fst _ _ ≫ ι₀ ≫ h)
  let g₁ : (Δ[m + 1] : SSet.{u + 1}) ⟶ (ihom K).obj kanComplexNerve.{u} := curry (snd _ _ ≫ w)
  obtain ⟨f, hf₀, hf₁, hfS⟩ := exists_glueEnds S
    (curry ((α_ K (S : SSet.{u + 1}) Δ[1]).inv ≫ G)) g₀ g₁
    (by
      rw [← curry_natural_left, ← curry_natural_left, whiskerLeft_fst_assoc]
      refine congrArg curry ?_
      ext d x
      exact congrArg (fun φ => φ.app d x) h₀)
    (by
      rw [← curry_natural_left, ← curry_natural_left, whiskerLeft_snd_assoc, hw]
      refine congrArg curry ?_
      ext d x
      exact congrArg (fun φ => φ.app d x) h₁)
  have hu₀ : ∀ d (k : K.obj d) (y : (U : SSet.{u + 1}).obj d), y.1.2 = endSimplex d 0 →
      (uncurry f).app d (k, y) = (ι₀ ≫ h).app d k := fun d k y hy => by
    have e : (uncurry f).app d (k, y) = (uncurry g₀).app d (k, y.1.1) :=
      congrArg (fun F => ((ihom.ev K).app _).app d (k, F)) (hf₀ d y hy)
    rw [uncurry_curry] at e
    exact e
  have hu₁ : ∀ d (k : K.obj d) (y : (U : SSet.{u + 1}).obj d), y.1.2 = endSimplex d 1 →
      (uncurry f).app d (k, y) = w.app d y.1.1 := fun d k y hy => by
    have e : (uncurry f).app d (k, y) = (uncurry g₁).app d (k, y.1.1) :=
      congrArg (fun F => ((ihom.ev K).app _).app d (k, F)) (hf₁ d y hy)
    rw [uncurry_curry] at e
    exact e
  have huS : ∀ d (k : K.obj d) (y : (U : SSet.{u + 1}).obj d) (hy : y.1.1 ∈ S.obj d),
      (uncurry f).app d (k, y) = G.app d ((k, ⟨y.1.1, hy⟩), y.1.2) := fun d k y hy => by
    have e : (uncurry f).app d (k, y) =
        (uncurry (curry ((α_ K (S : SSet.{u + 1}) Δ[1]).inv ≫ G))).app d
          (k, (⟨y.1.1, hy⟩, y.1.2)) :=
      congrArg (fun F => ((ihom.ev K).app _).app d (k, F)) (hfS d y hy)
    rw [uncurry_curry] at e
    exact e
  have hends : ∀ {d} (y : (U : SSet.{u + 1}).obj d), y.1.2 = endSimplex d 0 ∨
      y.1.2 = endSimplex d 1 ∨ y.1.1 ∈ S.obj d := fun {d} y => by
    rcases (Subcomplex.mem_unionProd_iff _ _ y.1).1 y.2 with h | h
    · obtain ⟨j, hj⟩ := exists_eq_endSimplex_of_mem_boundary h
      fin_cases j
      · exact Or.inl hj
      · exact Or.inr (Or.inl hj)
    · exact Or.inr (Or.inr h)
  have hmemU : ∀ {d} (a : (Δ[m + 1] : SSet.{u + 1}).obj d) (j : Fin 2),
      (a, endSimplex d j) ∈ U.obj d := fun a j =>
    (Subcomplex.mem_unionProd_iff _ _ _).2
      (Or.inl ((∂Δ[1] : (Δ[1] : SSet.{u + 1}).Subcomplex).map _ (by simp [boundary_obj_eq_univ])))
  have hvert : ∀ l : ((Δ[m + 1] : SSet.{u + 1}) ⊗ Δ[1]) _⦋0⦌, l ∈ U.obj _ := fun l =>
    (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl (by simp [boundary_obj_eq_univ]))
  -- over the upwards closed part
  let L : SSet.{u + 1} := (Δ[m + 1] : SSet.{u + 1}) ⊗ Δ[1]
  have hz : ∀ {d} (z z' : (Δ[0] : SSet.{u + 1}).obj d), z = z' := fun z z' =>
    stdSimplex.objEquiv.injective (SimplexCategory.isTerminalZero.hom_ext _ _)
  obtain ⟨wP, -, hwP, -, -⟩ := isCoCartesianFibration_toPoint.{u}.exists_family_extension h₀P U.ι
    (SSet.const (nerveEquiv.symm PUnit.unit))
    (i ▷ (U : SSet.{u + 1}) ≫ uncurry f)
    (lift (lift (stdSimplex.isTerminalObj₀.from L) (fst _ _)) (snd _ _) ≫ G₀)
    (hom_oneObj_ext _ _ _) (hom_oneObj_ext _ _ _)
    (by
      ext d y
      let k : K.obj d :=
        i.app d ((SSet.const (nerveEquiv.symm x₀) : (U : SSet.{u + 1}) ⟶ nerve P).app d y)
      change (uncurry f).app d (k, y) =
        G₀.app d (((stdSimplex.isTerminalObj₀.from L).app d y.1, y.1.1), y.1.2)
      have hk : k = c.app d ((stdSimplex.isTerminalObj₀.from L).app d y.1) :=
        ((congrArg (fun φ : (U : SSet.{u + 1}) ⟶ K => φ.app d y) (SSet.const_comp _ i)).trans
          (congrArg (fun φ : (U : SSet.{u + 1}) ⟶ K => φ.app d y)
            (SSet.comp_const (U.ι ≫ stdSimplex.isTerminalObj₀.from L) _).symm))
      rcases hends y with hy | hy | hy
      · rw [hu₀ d k y hy, hy, hk]
        refine Eq.trans ?_ (congrArg
          (fun φ : (Δ[0] : SSet.{u + 1}) ⊗ Δ[m + 1] ⟶ kanComplexNerve.{u} =>
            φ.app d ((stdSimplex.isTerminalObj₀.from L).app d y.1, y.1.1)) e₀).symm
        exact congrArg (fun φ : (Δ[0] : SSet.{u + 1}) ⟶ kanComplexNerve.{u} =>
          φ.app d _) (hcp.trans (congrArg (fun z => ι₀ ≫ SSet.const z) hpt.symm))
      · rw [hu₁ d k y hy, hy]
        exact (congrArg (fun φ : (Δ[0] : SSet.{u + 1}) ⊗ Δ[m + 1] ⟶ kanComplexNerve.{u} =>
          φ.app d ((stdSimplex.isTerminalObj₀.from L).app d y.1, y.1.1)) e₁).symm
      · rw [huS d k y hy, hk]
        exact (congrArg (fun φ => φ.app d
          (((stdSimplex.isTerminalObj₀.from L).app d y.1,
            (⟨y.1.1, hy⟩ : (S : SSet.{u + 1}).obj d)), y.1.2)) hG₀).symm)
    (fun e y => by
      change IsCoCartesianEdge toPoint ((uncurry f).app _ (i.app _ e, (U : SSet.{u + 1}).σ 0 y))
      have hy : ∀ j : Fin 2, y.1.2 = stdSimplex.obj₀Equiv.symm j →
          (((U : SSet.{u + 1}).σ 0 y).1).2 = endSimplex (op ⦋1⦌) j := fun j hj => by
        change (Δ[1] : SSet.{u + 1}).σ 0 y.1.2 = _
        rw [hj]
        refine stdSimplex.ext _ _ fun l => ?_
        rfl
      obtain ⟨j, hj⟩ := stdSimplex.obj₀Equiv.symm.surjective y.1.2
      fin_cases j
      · rw [hu₀ _ _ _ (hy 0 hj.symm)]
        have e' : i ≫ ι₀ ≫ h = SSet.const pt' :=
          PointComma.hom_eq_of_forall_eq_point hin fun a => InfinityCat.const_app_vertex _ a
        rw [show (ι₀ ≫ h).app _ (i.app _ e) = _ from
          congrArg (fun φ : nerve P ⟶ kanComplexNerve.{u} => φ.app _ e) e']
        exact isCoCartesianEdge_σ_toPoint pt'
      · rw [hu₁ _ _ _ (hy 1 hj.symm)]
        change IsCoCartesianEdge toPoint (w.app _ ((Δ[m + 1] : SSet.{u + 1}).σ 0 y.1.1))
        rw [σ_naturality_apply]
        exact isCoCartesianEdge_σ_toPoint _)
  -- the rest starts at the empty space
  have : Mono (i ▷ L) := (NatTrans.mono_iff_mono_app _).2 fun Δ =>
    (mono_iff_injective _).2 fun a b hab => Prod.ext
      ((mono_iff_injective (i.app Δ)).1 inferInstance (congrArg Prod.fst hab :))
      (congrArg Prod.snd hab :)
  have : Mono (K ◁ U.ι) := (NatTrans.mono_iff_mono_app _).2 fun Δ =>
    (mono_iff_injective _).2 fun a b hab => Prod.ext (congrArg Prod.fst hab :)
      (Subtype.ext (congrArg Prod.snd hab :))
  obtain ⟨q, hq₁, hq₂⟩ := exists_map_on_union (i ▷ L) (K ◁ U.ι) wP (uncurry f) (by
    rintro d ⟨z, l⟩ ⟨k, y⟩ hab
    obtain rfl : i.app d z = k := (congrArg Prod.fst hab :)
    obtain rfl : l = y.1 := (congrArg Prod.snd hab :)
    exact congrArg (fun φ => φ.app d (z, y)) hwP)
  let A : (K ⊗ L).Subcomplex := Subcomplex.range (i ▷ L) ⊔ Subcomplex.range (K ◁ U.ι)
  have hA : ∀ b : (K ⊗ L) _⦋0⦌, b ∈ A.obj _ := fun b => Or.inr ⟨(b.1, ⟨b.2, hvert _⟩), rfl⟩
  obtain ⟨F, hF⟩ := isStronglyInitial_emptyV.exists_extension A hA q fun n b hb hbA => by
    set b₀ := (K ⊗ L).map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0).op b with hb₀
    have hk : b₀.1 ∉ (Subcomplex.range i).obj _ := fun hmem => by
      obtain ⟨z, hz⟩ := hup _ b.1 hmem
      exact hbA (Or.inl ⟨(z, b.2), Prod.ext hz rfl⟩)
    have ht : b₀.2.2 = endSimplex (op ⦋0⦌) 0 := by
      by_contra hne
      have h1 : b.2.2 0 = 1 := by
        by_contra h0
        refine hne (stdSimplex.ext _ _ fun l => ?_)
        obtain rfl : l = 0 := Fin.ext (by omega)
        change b.2.2 0 = 0
        exact (show ∀ a : Fin 2, a ≠ 1 → a = 0 by decide) _ h0
      refine hbA (Or.inr ⟨(b.1, ⟨b.2, (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl ?_)⟩), rfl⟩)
      intro hs
      obtain ⟨l, hl⟩ := hs 0
      have : b.2.2 0 ≤ b.2.2 l := stdSimplex.monotone_apply b.2.2 (Fin.zero_le l)
      rw [h1, show b.2.2 l = 0 from hl] at this
      exact absurd this (by decide)
    refine Eq.trans ?_ (hout _ hk)
    refine (hq₂ _ (b₀.1, ⟨b₀.2, hvert _⟩) (Or.inr ⟨_, rfl⟩)).trans ?_
    exact hu₀ _ _ _ ht
  have hFK : ∀ d (k : K.obj d) (y : (U : SSet.{u + 1}).obj d),
      F.app d (k, y.1) = (uncurry f).app d (k, y) := fun d k y =>
    (congrArg (fun φ => φ.app d ⟨(k, y.1), Or.inr ⟨(k, y), rfl⟩⟩) hF).trans (hq₂ d (k, y) _)
  refine ⟨altSlice.lift ((α_ K Δ[m + 1] Δ[1]).hom ≫ F) w ?_ ?_, ?_⟩
  · ext d ⟨k, a⟩
    exact (hFK d k ⟨(a, endSimplex d 0), hmemU a 0⟩).trans (hu₀ d k _ rfl)
  · ext d ⟨k, a⟩
    exact (hFK d k ⟨(a, endSimplex d 1), hmemU a 1⟩).trans (hu₁ d k _ rfl)
  · rw [altSlice.comp_lift]
    congr 1
    ext d ⟨⟨k, a⟩, t⟩
    exact (hFK d k ⟨(a.1, t), (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr a.2)⟩).trans
      (huS d k _ a.2)

end SSet.TruthValues

end
