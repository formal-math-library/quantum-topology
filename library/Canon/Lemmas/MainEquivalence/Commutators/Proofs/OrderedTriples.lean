import Canon.Lemmas.MainEquivalence.Commutators.Proofs.TripleJoins

/-!
# Three colours of sheaves in their order

The colours of three sheaves are joined in their order: the first two at first, or the last two.
Between the two steps a sheaf may be mapped to another one.  The results agree if the maps of
sheaves do.

## Main results

* `SatakeTheory.MainEquivalence.SheafPair.hom_ext`: maps to a pair of colours.
* `SatakeTheory.MainEquivalence.SheafTriple.FirstJoin.comp_join_eq`: three colours in their order.
-/

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack
  LanglandsStatement InfinityCat InfinityCat.Operators LanglandsSpectral.RankOne
  SatakeTheory.CoarseFunctor FactorisationOperad
open LanglandsTheory.RanTuples (Labels)
open SatakeTheory.CoarseFunctor.SheafReading (sheafRelabel)

noncomputable section

namespace SatakeTheory.MainEquivalence

section Squares

variable {C D : Type*} [Category* C] [Category* D]

private theorem exists_isHomLift (p : C ⥤ D) {a b : C} {S : D} (h : p.obj b = S) (φ : a ⟶ b) :
    ∃ f : p.obj a ⟶ S, p.IsHomLift f φ := by
  subst h
  exact ⟨p.map φ, inferInstance⟩

private theorem comp_eq_of_square {a b b' c c' : C} {f : a ⟶ b} {g : b ⟶ c} {x : b ⟶ b'}
    {g' : b' ⟶ c'} {v : c ⟶ c'} {t : a ⟶ c} (h : x ≫ g' = g ≫ v) (h' : f ≫ g = t) :
    t ≫ v = (f ≫ x) ≫ g' := by
  rw [Category.assoc, h, ← h', Category.assoc]

variable (G : C ⥤ D)

private theorem eq_comp_map_id {a : D} {b : C} (f : a ⟶ G.obj b) : f = f ≫ G.map (𝟙 b) := by
  simp

variable {G}

private theorem comp_map_comp {a b b' : D} {c c' d e : C} {f : a ⟶ b} {x : b ⟶ b'}
    {j : b ⟶ G.obj c} {j' : b' ⟶ G.obj c'} {y : c ⟶ c'} {z : a ⟶ G.obj e} {i : e ⟶ c}
    (h : x ≫ j' = j ≫ G.map y) (h' : f ≫ j = z ≫ G.map i) (v : c' ⟶ d) :
    (f ≫ x) ≫ j' ≫ G.map v = z ≫ G.map (i ≫ y ≫ v) := by
  rw [Category.assoc, reassoc_of% h, reassoc_of% h']
  simp

end Squares

variable {r s t l m n : ℕ} {k : Type u} [Field k] [CharZero k] [SSet.Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {X : Over (Spec (CommRingCat.of k))}
  {W : Prestack k} {𝒴 : Type*} [Category* 𝒴] {P : 𝒴 ⥤ FactorisationOperad.{u + 1}} {𝒞 : ℕ → Type*}
  [∀ n, Category* (𝒞 n)] {O : ∀ n, 𝒞 n ⥤ FinPtd.{u + 1}} {R : SheafReading hm X W P O}
  {A : ColoursQCoh hm (spreadPrestack X W (Labels.{u} r))}
  {V : ColoursQCoh hm (spreadPrestack X W (Labels.{u} s))}
  {U : ColoursQCoh hm (spreadPrestack X W (Labels.{u} t))}

/-- **Maps to a pair of colours** are equal if their parts are. -/
theorem SheafPair.hom_ext (hP : HasTuples P) (E : SheafPair R A V) {y : 𝒴} {p q : y ⟶ E.tuple}
    (h₀ : p ≫ E.fst = q ≫ E.fst) (h₁ : p ≫ E.snd = q ≫ E.snd) : p = q := by
  obtain ⟨f, hf⟩ := exists_isHomLift P E.obj_tuple p
  obtain ⟨g, hg⟩ := exists_isHomLift P E.obj_tuple q
  have key {b : Fin 2} {x : 𝒴} {π : E.tuple ⟶ x}
      (hπ : P.IsHomLift (positionMap (pairColours r s) b) π) (h : p ≫ π = q ≫ π) :
      f ≫ positionMap (pairColours r s) b = g ≫ positionMap (pairColours r s) b := by
    have h₁ := isHomLift_comp hf hπ rfl
    have h₂ := isHomLift_comp hg hπ rfl
    rw [← h] at h₂
    exact (IsHomLift.fac P (f ≫ positionMap (pairColours r s) b) (p ≫ π)).trans
      (IsHomLift.fac P (g ≫ positionMap (pairColours r s) b) (p ≫ π)).symm
  have e : f = g := hom_ext_positionMap fun (b : Fin 2) => match b with
    | 0 => key E.isStronglyCocartesian_fst.toIsHomLift h₀
    | 1 => key E.isStronglyCocartesian_snd.toIsHomLift h₁
  exact hom_ext_couple f hP E.isStronglyCocartesian_fst E.isStronglyCocartesian_snd hf (e ▸ hg)
    h₀ h₁

namespace SheafTriple

variable {E : SheafTriple R A V U} {φ₁ : Fin (r + 1) → Fin (l + 1)}
  {ψ₁ : Fin (s + 1) → Fin (l + 1)} {h₁ : AreJointlySurjective φ₁ ψ₁}
  {φ₃ : Fin (s + 1) → Fin (m + 1)} {ψ₃ : Fin (t + 1) → Fin (m + 1)}
  {h₃ : AreJointlySurjective φ₃ ψ₃} {χ₁ : Fin (l + 1) → Fin (n + 1)}
  {χ₃ : Fin (m + 1) → Fin (n + 1)} {ω₁ : Fin (r + 1) → Fin (n + 1)}
  {ω₂ : Fin (s + 1) → Fin (n + 1)} {ω₃ : Fin (t + 1) → Fin (n + 1)}
  {B : ColoursQCoh hm (spreadPrestack X W (Labels.{u} l))}
  {C : ColoursQCoh hm (spreadPrestack X W (Labels.{u} m))}
  {D : ColoursQCoh hm (spreadPrestack X W (Labels.{u} n))}

/-- **Three colours in their order**: the first two, or the last two, may be joined first and mapped
to another colour. -/
theorem FirstJoin.comp_join_eq (hP : HasTuples P) (F : E.FirstJoin h₁) (L : E.LastJoin h₃)
    (e₁ : ∀ i, χ₁ (φ₁ i) = ω₁ i) (e₂ : ∀ i, χ₁ (ψ₁ i) = ω₂ i) (e₂' : ∀ i, χ₃ (φ₃ i) = ω₂ i)
    (e₃ : ∀ i, χ₃ (ψ₃ i) = ω₃ i) (k₁ : AreJointlySurjective χ₁ ω₃)
    (k₃ : AreJointlySurjective ω₁ χ₃) {v : (sheafRelabel ψ₁).obj V ⊗ (sheafRelabel φ₁).obj A ⟶ B}
    {w : (sheafRelabel ψ₃).obj U ⊗ (sheafRelabel φ₃).obj V ⟶ C}
    {v' : (sheafRelabel ω₃).obj U ⊗ (sheafRelabel χ₁).obj B ⟶ D}
    {w' : (sheafRelabel χ₃).obj C ⊗ (sheafRelabel ω₁).obj A ⟶ D}
    (H : ((relabelTensor e₂' e₃ U V).hom ≫ (sheafRelabel χ₃).map w) ▷ (sheafRelabel ω₁).obj A ≫
        w' = (α_ _ _ _).hom ≫ (sheafRelabel ω₃).obj U ◁ ((relabelTensor e₁ e₂ V A).hom ≫
          (sheafRelabel χ₁).map v) ≫ v')
    {F' : SheafPair R B U} {p : E.tuple ⟶ F'.tuple}
    (h : p ≫ F'.fst = F.select ≫ (F.pair.join h₁ (Equiv.refl _)).total ≫ (R.colour l).map v)
    (h' : p ≫ F'.snd = E.trd) {L' : SheafPair R A C} {q : E.tuple ⟶ L'.tuple}
    (k : q ≫ L'.fst = E.fst)
    (k' : q ≫ L'.snd = L.select ≫ (L.pair.join h₃ (Equiv.refl _)).total ≫ (R.colour m).map w) :
    q ≫ (L'.join k₃ (Equiv.refl _)).total ≫ (R.colour n).map w' =
      p ≫ (F'.join k₁ (Equiv.refl _)).total ≫ (R.colour n).map v' := by
  obtain ⟨c, ⟨hb, hc⟩, -⟩ := E.existsUnique_total (ω₁ := ω₁) (ω₂ := ω₂) (ω₃ := ω₃)
    (f := tripleFirst (ω₃ := ω₃) (Equiv.refl _) h₁ e₁ e₂ ≫ pairedJoin k₁ (Equiv.refl _))
      fun (a : Fin 3) => match a with | 0 => rfl | 1 => rfl | 2 => rfl
  have cF := F.comp_join e₁ e₂ (o := Equiv.refl _) (o' := Equiv.refl _) (h' := k₁) hc
    (congrArg Subtype.val hb)
  have cL := L.comp_join e₂' e₃ (o := Equiv.refl _) (o' := Equiv.refl _) (h' := k₃) hc
    ((congrArg Subtype.val hb).trans (joinFirst_joinPair h₁ h₃ k₁ k₃ e₁
      (fun i => (e₂ i).trans (e₂' i).symm) fun i => (e₃ i).symm))
  obtain ⟨x, -, hx₁, hx₂, hx⟩ := F.joined.exists_map hP F' v (𝟙 U)
  obtain ⟨y, -, hy₁, hy₂, hy⟩ := L.joined.exists_map hP L' (𝟙 A) w
  have ep : p = F.arrow (Equiv.refl _) ≫ x := F'.hom_ext hP
    (h.trans ((Category.assoc _ _ _).symm.trans (comp_eq_of_square hx₁ (F.arrow_fst _))))
    (h'.trans ((eq_comp_map_id _ _).trans (comp_eq_of_square hx₂ (F.arrow_snd _))))
  have eq : q = L.arrow (Equiv.refl _) ≫ y := L'.hom_ext hP
    (k.trans ((eq_comp_map_id _ _).trans (comp_eq_of_square hy₁ (L.arrow_fst _))))
    (k'.trans ((Category.assoc _ _ _).symm.trans (comp_eq_of_square hy₂ (L.arrow_snd _))))
  refine (congrArg (· ≫ _) eq).trans (Eq.trans ?_ (congrArg (· ≫ _) ep).symm)
  refine (comp_map_comp (hy k₃ _) cL w').trans (Eq.trans (congrArg (fun z => c.total ≫
    (R.colour n).map z) ?_) (comp_map_comp (hx k₁ _) cF v').symm)
  rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, tensorHom_id, id_tensorHom,
    firstIso_hom, ← comp_whiskerRight_assoc, H]
  simp

end SheafTriple

end SatakeTheory.MainEquivalence
