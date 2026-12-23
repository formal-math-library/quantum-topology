import Canon.Lemmas.FurtherTheory.QCModule.ActionValues
import Canon.Lemmas.InfinityCat.CoCartesianSectionsTransport
import Canon.Lemmas.SatakeTheory.Tori.Orbit.FamilyObjects
import Canon.Lemmas.SatakeTheory.Tori.Orbit.FamilyValues
import Canon.Lemmas.SatakeTheory.Tori.Orbit.Proofs.Rescale

/-!
# Sections with equivalent values over a category with a terminal object

Two coCartesian sections over the nerve of a category with a terminal object `t`, whose values have
discrete mapping spaces, are equivalent as soon as their values are so one by one, and these
equivalences have the same image under a functor out of the fibre over `t` that is injective on the
arrows between the values.

## Main results

* `SatakeTheory.exists_vertexIso_of_terminal`
-/

universe w v v'

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace SatakeTheory

variable {O B : Type w} [Category.{0} O] [Category.{0} B] {R S N : SSet.{w}} {r : R ⟶ nerve O}
  {m : B ⥤ O} {ev : nerve B ⊗ S ⟶ R} {a a' : N ⟶ S}

/-- Families with equivalent values at an object have equivalent members there. -/
theorem IsFamilyObject.vertexIso (hS : IsFamilyObject r (nerveMap m) ev) [Quasicategory S]
    [Quasicategory N] {x : N _⦋0⦌} (h : AreNaturallyEquivalentOver r
      (memberSection (nerve B ◁ a ≫ ev) x) (memberSection (nerve B ◁ a' ≫ ev) x)) :
    S.VertexIso (a.app _ x) (a'.app _ x) := by
  have h' := CatTransfer.areNaturallyEquivalentOver_comp_left (fst (nerve B) N) h
  have hx (a : N ⟶ S) : fst (nerve B) N ≫ memberSection (nerve B ◁ a ≫ ev) x =
      nerve B ◁ (SSet.const x ≫ a) ≫ ev := by
    rw [whiskerLeft_comp, Category.assoc]
    simp only [← Category.assoc]
    refine congrArg (fun φ => (φ ≫ _) ≫ ev) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_) <;> simp
  have hc (a : N ⟶ S) : (SSet.const x ≫ a).app (op ⦋0⦌) x = a.app _ x :=
    congrArg (a.app _) (SSet.const_app_vertex x x)
  rw [hx, hx] at h'
  exact hc a ▸ hc a' ▸ FurtherTheory.ModuleObjects.vertexIso_app (hS.equivalent h') x

/-- **Sections with equivalent values over a category with a terminal object.**  Here `S` consists
of the sections over a functor `m`, the values `v b` and `v' b` are those of two families `a` and
`a'` of coCartesian sections, and `T b` is transport from the fibre at `b` to that at the terminal
object `t`. -/
theorem exists_vertexIso_of_terminal {t : B} (ht : IsTerminal t) (hr : IsCoCartesianFibration r)
    (hS : IsFamilyObject r (nerveMap m) ev) [Quasicategory S] [Quasicategory N]
    (ha : ∀ x {b b' : B} (f : b ⟶ b'),
      IsCoCartesianEdge r (ev.app _ ((nerve.edgeMk f).edge, S.σ 0 (a.app _ x))))
    (ha' : ∀ x {b b' : B} (f : b ⟶ b'),
      IsCoCartesianEdge r (ev.app _ ((nerve.edgeMk f).edge, S.σ 0 (a'.app _ x))))
    {v v' : ∀ b, N ⟶ (fibre r (nerveEquiv.symm (m.obj b)) : SSet.{w})}
    (hv : ∀ b, v b ≫ (fibre r _).ι = lift (SSet.const (nerveEquiv.symm b)) a ≫ ev)
    (hv' : ∀ b, v' b ≫ (fibre r _).ι = lift (SSet.const (nerveEquiv.symm b)) a' ≫ ev)
    {T : ∀ b, (fibre r (nerveEquiv.symm (m.obj b)) : SSet.{w}) ⟶
      fibre r (nerveEquiv.symm (m.obj t))}
    (hT : ∀ b, IsAssociatedFunctor r (nerve.edgeMk (m.map (ht.from b))) (T b)) :
    ∃ (θ : ∀ b, (hoFunctor.map (v b)).toFunctor ⋙ (hoFunctor.map (T b)).toFunctor ≅
        (hoFunctor.map (v t)).toFunctor)
      (θ' : ∀ b, (hoFunctor.map (v' b)).toFunctor ⋙ (hoFunctor.map (T b)).toFunctor ≅
        (hoFunctor.map (v' t)).toFunctor),
      ∀ {𝒱 : Type v'} [Category.{v} 𝒱]
        (W : hoFunctor.obj (fibre r (nerveEquiv.symm (m.obj t)) : SSet.{w}) ⥤ 𝒱) (x : N _⦋0⦌)
        (φ : W.obj (hoObj ((v t).app _ x)) ≅ W.obj (hoObj ((v' t).app _ x))),
        (∀ b (e e' : hoObj ((v b).app _ x) ⟶ hoObj ((v' b).app _ x)),
          W.map ((hoFunctor.map (T b)).toFunctor.map e) =
            W.map ((hoFunctor.map (T b)).toFunctor.map e') → e = e') →
        (∀ b, ∃ e : hoObj ((v b).app _ x) ≅ hoObj ((v' b).app _ x),
          W.map ((hoFunctor.map (T b)).toFunctor.map e.hom) ≫ W.map ((θ' b).hom.app (hoObj x)) =
            W.map ((θ b).hom.app (hoObj x)) ≫ φ.hom) →
        (∀ b, ∀ y ∈ ({(v b).app _ x, (v' b).app _ x} : Set _),
          ∀ z ∈ ({(v b).app _ x, (v' b).app _ x} : Set _), ∀ (n : ℕ)
            (β : (∂Δ[n + 2] : SSet.{w}) ⟶ SSet.mapSpace (fibre r _ : SSet.{w}) y z),
              ∃ σ : Δ[n + 2] ⟶ SSet.mapSpace (fibre r _ : SSet.{w}) y z, ∂Δ[n + 2].ι ≫ σ = β) →
        S.VertexIso (a.app _ x) (a'.app _ x) := by
  have := hr.1
  have sq := IsPullback.of_hasPullback r (nerveMap m)
  have hq : IsCoCartesianFibration (pullback.snd r (nerveMap m)) := .of_isPullback sq hr
  have := hq.1
  have := quasicategory_of_innerFibration (pullback.snd r (nerveMap m))
  choose e hep heq using exists_fibre_baseChange sq
  choose τ hτ using fun b => exists_natTrans_of_isAssociatedFunctor sq (hT b) (hep b) (heq b)
    (hep t) (heq t)
  obtain ⟨E, hEp, hEq, hEc, hvj, θ, hθ⟩ :=
    exists_family_baseChange sq hS.comp ha hep heq (isFibreModel_mapHo (e t)) hτ hv
  obtain ⟨E', hEp', hEq', hEc', hvj', θ', hθ'⟩ :=
    exists_family_baseChange sq hS.comp ha' hep heq (isFibreModel_mapHo (e t)) hτ hv'
  refine ⟨θ, θ', fun W x φ hinj hφ hfill => ?_⟩
  have hF : memberSection E x ≫ pullback.snd r (nerveMap m) = 𝟙 _ := by
    rw [Category.assoc, hEq, lift_fst]
  have hF' : memberSection E' x ≫ pullback.snd r (nerveMap m) = 𝟙 _ := by
    rw [Category.assoc, hEq', lift_fst]
  obtain ⟨α, hα⟩ := exists_iso_of_fibres ht (isCocartesian_nerveHoFunctor_map _ hF (hEc x))
    (fun m => (isCocartesian_nerveHoFunctor_map _ hF' (hEc' x) m).toIsHomLift)
    (fun b => isFibreModel_mapHo (e b)) hτ (fun b => (θ b).app (HomotopyCategory.mk x))
    (fun b => (θ' b).app (HomotopyCategory.mk x)) (fun b => hθ b x) (fun b => hθ' b x) W φ.hom hinj
    hφ
  -- the values of the two sections lie in the fibres
  have key (b : B) : ∀ σ ∈ ({memberSection E x, memberSection E' x} : Set _),
      ∃ z ∈ ({(v b).app _ x, (v' b).app _ x} : Set _),
        ((e b).hom.app _ z).1 = σ.app (op ⦋0⦌) (nerveEquiv.symm b) ∧
          σ ≫ pullback.snd r (nerveMap m) = 𝟙 _ ∧
            ∀ e, IsCoCartesianEdge (pullback.snd r (nerveMap m)) (σ.app _ e) := by
    rintro _ (rfl | rfl)
    · exact ⟨_, Or.inl rfl, memberSection_app_vertex (hvj b) x, hF, hEc x⟩
    · exact ⟨_, Or.inr rfl, memberSection_app_vertex (hvj' b) x, hF', hEc' x⟩
  have h := areNaturallyEquivalentOver_of_nerveHoFunctor_iso _
    {d | ∃ σ ∈ ({memberSection E x, memberSection E' x} : Set _), ∃ s, σ.app _ s = d} (by
      rintro _ ⟨σ, hσ, s, rfl⟩ _ ⟨σ', hσ', s', rfl⟩ n β
      obtain ⟨b, rfl⟩ := nerveEquiv.symm.surjective s'
      obtain ⟨z, hz, hzσ, hσq, hσc⟩ := key b σ hσ
      obtain ⟨y, hy, hyσ, -⟩ := key b σ' hσ'
      exact exists_filler_mapSpace_of_section hq hσq hσc hzσ hyσ
        (fun n => exists_filler_mapSpace_app (e b).hom (hfill b z hz y hy n)) s n β)
    hF hF' (fun s => ⟨_, Or.inl rfl, s, rfl⟩) (fun s => ⟨_, Or.inr rfl, s, rfl⟩) α hα
  refine hS.vertexIso ?_
  rw [← hEp, ← hEp']
  exact h.comp_of_comm (pullback.fst _ _) (nerveMap m) sq.w

end SatakeTheory
