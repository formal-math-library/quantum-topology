/-
Hypercohomology of the perverse sheaf of a splitting of a space with trivial group.
-/
import Canon.Lemmas.ClassicalLanglands.Hypercohomology.Flasque
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Family.FramedCover
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Orbit.PieceHypercohomology
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Splitting.FramedGenerators
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Splitting.FramedPair
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Vanishing.Count
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Vanishing.FramedOrientingForm
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Vanishing.GeneratorNaturality

/-!
# Trivial fundamental group

When the group of the space is trivial the framed Lagrangians of a splitting meet in one point,
and the hypercohomology of a perverse sheaf of the pair is concentrated in degree zero.

## Main results

* `FarTopology.SkeinFloer.rigid_of_subsingleton`
* `FarTopology.SkeinFloer.rank_hypercohomology_eq_zero_of_subsingleton`
-/

open CategoryTheory CharacterVariety Matrix TrivSqZeroExt Opposite TopCat.Sheaf.Microlocal
open scoped MatrixGroups

noncomputable section

namespace FarTopology.SkeinFloer

/-- A group with one element is rigid, with one character. -/
theorem rigid_of_subsingleton (G : Type*) [Group G] [Subsingleton G] :
    (∀ τ : G →* SL(2, ℂ), (∃ v : Fin 2 → ℂ, v ≠ 0 ∧ ∀ γ, ∃ c : ℂ, (τ γ).1 *ᵥ v = c • v) →
      ∃ P : SL(2, ℂ), ∀ γ, (P * τ γ * P⁻¹).1 0 1 = 0 ∧ (P * τ γ * P⁻¹).1 1 0 = 0) ∧
    (∀ (ρ : G →* SL(2, ℂ)) (σ : G →* SL(2, DualNumber ℂ)),
      (∀ γ, (σ γ).1.map fst = (ρ γ).1) → ∃ A : Matrix (Fin 2) (Fin 2) ℂ,
        A.trace = 0 ∧ ∀ γ, (σ γ).1.map snd = A * (ρ γ).1 - (ρ γ).1 * A) ∧
    Finite (CharRing ℂ G →ₐ[ℂ] ℂ) ∧ (characterSet G).ncard = 1 := by
  have hc : Subsingleton (characterSet G) := by
    refine ⟨?_⟩
    rintro ⟨_, ρ, rfl⟩ ⟨_, ρ', rfl⟩
    have : ρ = ρ' := MonoidHom.ext fun γ => by rw [Subsingleton.elim γ 1, map_one, map_one]
    subst this
    rfl
  refine ⟨fun τ _ => ⟨1, fun γ => by simp [Subsingleton.elim γ 1]⟩,
    fun ρ σ _ => ⟨0, Matrix.trace_zero _ _, fun γ => ?_⟩,
    Finite.of_equiv _ characterPointsEquiv.symm, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Subsingleton.elim γ 1]
  · have : Nonempty (characterSet G) := ⟨⟨_, 1, rfl⟩⟩
    rw [← Nat.card_coe_set_eq, Nat.card_eq_one_iff_unique]
    exact ⟨hc, this⟩

/-- On a space with one point the global sections are the stalk. -/
def globalSectionsIsoStalk (R : Type) [CommRing R] {X : TopCat.{0}} [Subsingleton X] (x : X) :
    ClassicalLanglands.globalSections R X ≅ moduleStalk R x :=
  have key : ∀ F : X.Sheaf (ModuleCat.{0} R),
      Function.Bijective (F.presheaf.germ ⊤ x trivial) := fun F => by
    have htop : ∀ W : TopologicalSpace.Opens X, x ∈ W → W = ⊤ := fun W hW =>
      top_le_iff.1 fun y _ => (Subsingleton.elim x y) ▸ hW
    refine ⟨fun a b h => ?_, fun t => ?_⟩
    · obtain ⟨W, hW, i₁, i₂, e⟩ := F.presheaf.germ_eq x (TopologicalSpace.Opens.mem_top x)
        (TopologicalSpace.Opens.mem_top x) a b h
      obtain rfl := htop W hW
      rwa [Subsingleton.elim i₂ i₁, Subsingleton.elim i₁ (𝟙 _), op_id, F.presheaf.map_id] at e
    · obtain ⟨W, hW, a, ha⟩ := F.presheaf.exists_germ_eq t
      obtain rfl := htop W hW
      exact ⟨a, ha⟩
  NatIso.ofComponents
    (fun F => @asIso _ _ _ _ (F.presheaf.germ ⊤ x trivial)
      ((ConcreteCategory.isIso_iff_bijective _).2 (key F)))
    fun f => (TopCat.Presheaf.stalkFunctor_map_germ ⊤ x trivial f.hom).symm

/-- On a space with one point a vanishing stalk of a cohomology sheaf gives vanishing
hypercohomology. -/
theorem isZero_hypercohomology_of_subsingleton (R : Type) [CommRing R] {X : TopCat.{0}}
    [Subsingleton X] (x : X) (K : CochainComplex.Plus (X.Sheaf (ModuleCat.{0} R))) (i : ℤ)
    (h : Limits.IsZero ((moduleStalk R x).obj (K.obj.homology i))) :
    Limits.IsZero ((ClassicalLanglands.hypercohomology R X i).obj K) := by
  have hfl : ∀ j, TopCat.Sheaf.IsFlasque (K.obj.X j) := fun j => ⟨fun {U V} f => by
    rcases TopologicalSpace.Opens.eq_bot_or_top V.unop with hV | hV
    · have hT := TopCat.Sheaf.isTerminalOfEqEmpty (K.obj.X j) hV
      exact ((Limits.IsZero.iff_id_eq_zero _).2 (hT.hom_ext _ _)).epi _
    · obtain rfl : U = V := Opposite.unop_injective
        ((top_le_iff.1 (hV ▸ f.unop.le)).trans hV.symm)
      rw [Subsingleton.elim f (𝟙 U)]
      exact ((K.obj.X j).presheaf.map_id U).symm ▸ inferInstance⟩
  obtain ⟨e⟩ := ClassicalLanglands.nonempty_hypercohomologyIso_of_isFlasque K hfl i
  refine h.of_iso (e ≪≫ (HomologicalComplex.homologyFunctor _ _ i).mapIso
    ((NatIso.mapHomologicalComplex (globalSectionsIsoStalk R x) _).app K.obj) ≪≫
      (K.obj.sc i).mapHomologyIso (moduleStalk R x))

/-- **Trivial group**: the hypercohomology of a perverse sheaf of the framed Lagrangians vanishes
outside degree zero. -/
theorem rank_hypercohomology_eq_zero_of_subsingleton {k : Type} [Field k] [CharZero k]
    {Y : Type*} [TopologicalSpace Y] [T2Space Y] {g : ℕ} {U₀ U₁ : Set Y}
    (h : Manifold3.IsHeegaardSplitting g U₀ U₁) (μ : SplittingMarking g U₀ U₁)
    [Subsingleton (FundamentalGroup Y μ.base.1)]
    {K : CochainComplex.Plus (μ.framedPair.intersection.Sheaf (ModuleCat.{0} k))}
    (hK : IsPerverseSheafOfPair μ.framedPair k K) {i : ℤ} (hi : i ≠ 0) :
    Module.rank k ((ClassicalLanglands.hypercohomology k μ.framedPair.intersection i).obj K) =
      ((0 : ℕ) : Cardinal) := by
  obtain ⟨hd, hrig, _, -⟩ := rigid_of_subsingleton (FundamentalGroup Y μ.base.1)
  have : Subsingleton μ.framedPair.intersection := ⟨fun x y => by
    obtain ⟨η, hη⟩ := μ.exists_rep_of_mem_intersection h x
    obtain ⟨η', hη'⟩ := μ.exists_rep_of_mem_intersection h y
    refine Subtype.ext (funext fun s => ?_)
    have : matrixAt x.1 s = matrixAt y.1 s := by
      rw [hη, hη', Subsingleton.elim (μ.spaceGenerator s) 1, map_one, map_one]
    exact this⟩
  obtain ⟨hcov, c, S, hsurj, hopen, hconn⟩ := μ.exists_charts_of_rigid h hrig
  let Z : Unit → TopologicalSpace.Opens μ.framedPair.intersection := fun _ => ⊤
  have hdim : ∀ a : Unit, ∀ x ∈ Z a, ∀ η : FundamentalGroup Y μ.base.1 →* SL(2, ℂ),
      (∀ s, matrixAt x.1 s = (η (Splitting.surfaceToSpace U₀ U₁ μ.base
        (μ.surfaceGroup (PresentedGroup.of s)))).1) →
        Module.finrank ℂ (LinearMap.range (commutatorMap η)) = (fun _ : Unit => 0) a := by
    intro a x _ η _
    have : commutatorMap η = 0 := LinearMap.ext fun A => funext fun γ => by
      rw [commutatorMap_apply, Subsingleton.elim γ 1, map_one]
      simp
    simp [this]
  have hdis : Pairwise fun a b => Disjoint (Z a) (Z b) := fun a b hab =>
    absurd (Subsingleton.elim a b) hab
  obtain ⟨G⟩ := μ.nonempty_stalkGenerators h k hrig Z (fun _ => 0) hdis hdim (fun a hne => by
      let e : Fin μ.framedPair.halfDim ≃ Fin (g * 3 - 0) ⊕ Fin 0 :=
        (finCongr (Nat.sub_add_cancel (Nat.zero_le _)).symm).trans finSumFinEquiv.symm
      obtain ⟨ν, hν⟩ := exists_isOrientingForm_framedPair h μ hd hrig e
        (X := Subtype.val '' (Z a : Set μ.framedPair.intersection))
        (Subtype.coe_image_subset _ _) (fun _ ⟨y, hy, hyx⟩ => hyx ▸ hdim a y hy)
      exact ⟨_, e, ν, hν⟩)
    fun n l e ν c' c f z D => D.stalkHomologyMap_element k f
  obtain ⟨s, hs⟩ := G.exists_pieceGenerators (iSup_const) c S hsurj hopen hconn hK
  let _ := repTopology (FundamentalGroup Y μ.base.1)
  obtain ⟨-, E, -⟩ := exists_homeomorph_intersection μ h
  rw [Nat.cast_zero, rank_zero_iff]
  refine ModuleCat.subsingleton_of_isZero (isZero_hypercohomology_of_subsingleton k (E 1) K i
    ((hs i).1 (E 1) fun hx => ?_))
  obtain ⟨⟨_, hz⟩, -⟩ := TopologicalSpace.Opens.mem_iSup.1 hx
  exact hi (by simpa using hz.symm)

end FarTopology.SkeinFloer

end
