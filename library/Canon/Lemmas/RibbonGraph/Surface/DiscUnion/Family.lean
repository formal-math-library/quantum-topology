/-
Finitely many pairwise disjoint open pieces of a surface, and juxtaposition over all of them.
-/
import Canon.Lemmas.CategoryTheory.Linear.MultilinearFunctor
import Canon.Lemmas.RibbonGraph.Surface.DiscUnion.JuxtaposeFunctor

/-!
# Juxtaposition of a finite family

For finitely many pairwise disjoint open subsets `V i` of the surface `U`, families of boundaries
and of diagrams are placed beside each other, and this gives a functor on the product of the
skein categories of the pieces, linear in each variable. Its value on a family of diagrams is the
morphism of any diagram whose figure is the union of theirs. Every morphism of the product is
built from families of diagrams by composition and linear combinations in one variable, so this
property determines the functor.

## Main definitions

* `RibbonGraphB.SurfaceBoundary.juxtaposeFamily`: boundaries beside each other.
* `RibbonGraphB.SkeinCat.juxtaposeFamily`: the functor.

## Main statements

* `RibbonGraphB.SurfaceDiagram.exists_figure_iSup`: diagrams beside each other.
* `RibbonGraphB.SkeinCat.juxtaposeFamily_map_homMk`: the value on diagrams.
* `RibbonGraphB.SkeinCat.isMultilinear_juxtaposeFamily`: linearity in each variable.
* `RibbonGraphB.SkeinCat.pi_hom_induction`: the induction principle.
-/

open CategoryTheory MonoidalCategory Set Bundle TopologicalSpace
open scoped ContDiff Topology Manifold

universe w v u

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M]

section Boundary

variable {ι : Type*} [Finite ι] {V : ι → Opens M} {U : Opens M} (hle : ∀ i, V i ≤ U)
  (hdisj : Pairwise fun i j => Disjoint (V i : Set M) (V j))

omit [Category.{v} C] in
/-- Boundaries over pairwise disjoint pieces beside each other, as one boundary. -/
def SurfaceBoundary.juxtaposeFamily (X : ∀ i, SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) (V i) C) :
    SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C where
  pts := ⋃ i, (X i).pts
  finite := finite_iUnion fun i => (X i).finite
  mem_surface a ha :=
    let ⟨i, hi⟩ := mem_iUnion.1 ha
    hle i ((X i).mem_surface a hi)
  framing_ne_zero a ha :=
    let ⟨i, hi⟩ := mem_iUnion.1 ha
    (X i).framing_ne_zero a hi
  position_injective a ha b hb h := by
    obtain ⟨i, hi⟩ := mem_iUnion.1 ha
    obtain ⟨j, hj⟩ := mem_iUnion.1 hb
    rcases eq_or_ne i j with rfl | hij
    · exact (X i).position_injective a hi b hj h
    · exact absurd ((X j).mem_surface b hj) fun hb =>
        disjoint_left.1 (hdisj hij) ((X i).mem_surface a hi) (h ▸ hb)

/-- The vertical ribbons over boundaries beside each other are those over all of them. -/
theorem SurfaceBoundary.cylinder_juxtaposeFamily
    (X : ∀ i, SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) (V i) C) :
    (SurfaceBoundary.juxtaposeFamily hle hdisj X).cylinder = ⨆ i, (X i).cylinder := by
  refine Prod.ext ?_ ?_
  · rw [Prod.fst_iSup, iSup_eq_iUnion]
    ext z
    simp only [SurfaceBoundary.cylinder, SurfaceBoundary.juxtaposeFamily, mem_iUnion,
      mem_ofPred_eq]
    exact ⟨fun ⟨a, ⟨i, hi⟩, h⟩ => ⟨i, a, hi, h⟩, fun ⟨i, a, hi, h⟩ => ⟨a, ⟨i, hi⟩, h⟩⟩
  · rw [Prod.snd_iSup]
    exact (iSup_eq_bot.2 fun i => rfl).symm

end Boundary

variable [MonoidalCategory C] [RightRigidCategory C] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M]
  [IsOrientedAtlas M]

/-- A supremum over `Fin (n + 1)` is that of the first value and of the others. -/
theorem iSup_fin_succ {α : Type*} [CompleteLattice α] {n : ℕ} (f : Fin (n + 1) → α) :
    ⨆ i, f i = f 0 ⊔ ⨆ i : Fin n, f i.succ :=
  le_antisymm
    (iSup_le fun i => by
      refine Fin.cases ?_ (fun i => ?_) i
      · exact le_sup_left
      · exact le_sup_of_le_right (le_iSup (fun i : Fin n => f i.succ) i))
    (sup_le (le_iSup f 0) (iSup_le fun i => le_iSup f i.succ))

/-- Diagrams over pairwise disjoint pieces form one diagram. -/
theorem SurfaceDiagram.exists_figure_iSup : ∀ {n : ℕ} {V : Fin n → Opens M} {U : Opens M}
    (hle : ∀ i, V i ≤ U) (hdisj : Pairwise fun i j => Disjoint (V i : Set M) (V j))
    {X Y : ∀ i, SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) (V i) C}
    (T : ∀ i, SurfaceDiagram (V i) (X i) (Y i)),
    ∃ D : SurfaceDiagram U (SurfaceBoundary.juxtaposeFamily hle hdisj X)
      (SurfaceBoundary.juxtaposeFamily hle hdisj Y), D.figure = ⨆ i, (T i).figure
  | 0, V, U, hle, hdisj, X, Y, T => by
    have h : SurfaceBoundary.juxtaposeFamily hle hdisj Y =
        SurfaceBoundary.juxtaposeFamily hle hdisj X :=
      SurfaceBoundary.ext_pts (iUnion_congr fun i => i.elim0)
    rw [h, iSup_of_empty]
    refine ⟨verticals _, (isVertical_verticals _).trans ?_⟩
    rw [SurfaceBoundary.cylinder_juxtaposeFamily, iSup_of_empty]
  | n + 1, V, U, hle, hdisj, X, Y, T => by
    let W : Opens M := ⨆ i : Fin n, V i.succ
    obtain ⟨D, hD⟩ := exists_figure_iSup (U := W) (V := fun i => V i.succ)
      (fun i => le_iSup (fun i : Fin n => V i.succ) i)
      (hdisj.comp_of_injective (Fin.succ_injective n)) (fun i => T i.succ)
    have hW : W ≤ U := iSup_le fun i => hle i.succ
    have hVW : Disjoint (V 0 : Set M) W := by
      rw [show (W : Set M) = ⋃ i : Fin n, (V i.succ : Set M) from Opens.coe_iSup _]
      exact disjoint_iUnion_right.2 fun i => hdisj (Fin.succ_ne_zero i).symm
    refine ⟨((T 0).inclusion (hle 0)).union (D.inclusion hW)
      (disjoint_support_of_disjoint hVW (T 0) D) ?_ ?_, ?_⟩
    · exact iSup_fin_succ fun i => (X i).pts
    · exact iSup_fin_succ fun i => (Y i).pts
    · refine (figure_union _ _ _ _ _).trans ?_
      rw [iSup_fin_succ fun i => (T i).figure, ← hD]
      rfl

namespace SkeinCat

variable [BraidedCategory C] [Preadditive C] (k : Type w) [CommRing k] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] (θ : 𝟭 C ≅ 𝟭 C)

/-- A morphism that differs by identities of equal objects from the morphism of a diagram is the
morphism of a diagram. -/
theorem exists_homMk_eqToHom_comp {U : Opens M} {P P' Q Q' : SkeinCat k θ U}
    (T : SurfaceDiagram U (boundary k θ P) (boundary k θ Q)) (hP : P' = P) (hQ : Q = Q') :
    ∃ T' : SurfaceDiagram U (boundary k θ P') (boundary k θ Q'),
      eqToHom hP ≫ homMk k θ T ≫ eqToHom hQ = homMk k θ T' := by
  subst hP hQ
  exact ⟨T, (Category.id_comp _).trans (Category.comp_id _)⟩

/-- An identity of equal objects is the morphism of a diagram. -/
theorem exists_homMk_eq_eqToHom {U : Opens M} {P Q : SkeinCat k θ U} (h : P = Q) :
    ∃ T : SurfaceDiagram U (boundary k θ P) (boundary k θ Q), eqToHom h = homMk k θ T := by
  subst h
  exact ⟨SurfaceDiagram.verticals _,
    (homMk_eq_id k θ (SurfaceDiagram.isVertical_verticals _)).symm⟩

variable [T2Space M]

/-- Diagrams with equal figures between equal boundaries give the same morphism. -/
theorem eqToHom_comp_homMk_comp_eqToHom {U : Opens M}
    {X X' Y Y' : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C} (hX : X' = X) (hY : Y = Y')
    {T : SurfaceDiagram U X Y} {T' : SurfaceDiagram U X' Y'} (h : T.figure = T'.figure) :
    eqToHom (congrArg (obj k θ) hX) ≫ homMk k θ T ≫ eqToHom (congrArg (obj k θ) hY) =
      homMk k θ T' := by
  subst hX hY
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  exact homMk_eq_of_figure_eq k θ h.symm

section Induction

variable {ι : Type*} [Finite ι] [DecidableEq ι] {V : ι → Opens M}

omit [T2Space M] in
/-- **Induction on a product.** A property of families of morphisms holds for all of them if it
holds for families of diagrams and is kept by composition and, in each variable, by zero, sums
and multiples. -/
theorem pi_hom_induction {N : ∀ {P Q : ∀ i, SkeinCat k θ (V i)}, (P ⟶ Q) → Prop}
    (diagrams : ∀ {P Q : ∀ i, SkeinCat k θ (V i)}
      (T : ∀ i, SurfaceDiagram (V i) (boundary k θ (P i)) (boundary k θ (Q i))),
      N (P := P) (Q := Q) fun i => homMk k θ (T i))
    (comp : ∀ {P Q R : ∀ i, SkeinCat k θ (V i)} (f : P ⟶ Q) (g : Q ⟶ R), N f → N g → N (f ≫ g))
    (zero : ∀ {P Q : ∀ i, SkeinCat k θ (V i)} (f : P ⟶ Q) (j : ι), N (Function.update f j 0))
    (add : ∀ {P Q : ∀ i, SkeinCat k θ (V i)} (f : P ⟶ Q) (j : ι) (g g' : P j ⟶ Q j),
      N (Function.update f j g) → N (Function.update f j g') → N (Function.update f j (g + g')))
    (smul : ∀ {P Q : ∀ i, SkeinCat k θ (V i)} (f : P ⟶ Q) (j : ι) (a : k) (g : P j ⟶ Q j),
      N (Function.update f j g) → N (Function.update f j (a • g)))
    {P Q : ∀ i, SkeinCat k θ (V i)} (f : P ⟶ Q) : N f := by
  classical
  suffices key : ∀ (s : Finset ι) {P Q : ∀ i, SkeinCat k θ (V i)} (f : P ⟶ Q),
      (∀ i ∉ s, ∃ T : SurfaceDiagram (V i) (boundary k θ (P i)) (boundary k θ (Q i)),
        f i = homMk k θ T) → N f by
    have := Fintype.ofFinite ι
    exact key Finset.univ f fun i hi => absurd (Finset.mem_univ i) hi
  intro s
  induction s using Finset.induction with
  | empty =>
    intro P Q f hf
    choose T hT using fun i => hf i (Finset.notMem_empty i)
    rw [show f = fun i => homMk k θ (T i) from funext hT]
    exact diagrams T
  | @insert j s hj ih =>
    intro P Q f hf
    suffices slot : ∀ {A B : SkeinCat k θ (V j)} (g : A ⟶ B) {P Q : ∀ i, SkeinCat k θ (V i)}
        (f : P ⟶ Q) (hA : P j = A) (hB : Q j = B), f j = eqToHom hA ≫ g ≫ eqToHom hB.symm →
        (∀ i, i ≠ j → i ∉ s →
          ∃ T : SurfaceDiagram (V i) (boundary k θ (P i)) (boundary k θ (Q i)),
            f i = homMk k θ T) → N f from
      slot (f j) f rfl rfl (by simp) fun i hi hi' => hf i (by simp [hi, hi'])
    clear hf f P Q
    intro A B g
    induction g using hom_induction with
    | id A =>
      intro P Q f hA hB hg hf
      refine ih f fun i hi => ?_
      rcases eq_or_ne i j with rfl | hij
      · obtain ⟨T, hT⟩ := exists_homMk_eq_eqToHom k θ (hA.trans hB.symm)
        exact ⟨T, by rw [hg, ← hT]; simp⟩
      · exact hf i hij hi
    | @comp_homMk A D Y g T ihg =>
      intro P Q f hA hB hg hf
      obtain ⟨R, hR, hR', f₁, f₂, he, h1, h2, h3⟩ := Pi.exists_split f j
        (eqToHom hA ≫ g) (homMk k θ T ≫ eqToHom hB.symm) (by rw [hg]; simp only [Category.assoc])
      rw [← he]
      refine comp f₁ f₂ (ihg f₁ hA hR ?_ fun i hi hi' => ?_) (ih f₂ fun i hi => ?_)
      · rw [h1, Category.assoc]
      · obtain ⟨T', hT'⟩ := hf i hi hi'
        rw [(h3 i hi).1, hT']
        obtain ⟨T'', h⟩ := exists_homMk_eqToHom_comp k θ T' rfl (hR' i hi).symm
        exact ⟨T'', (Category.id_comp _).symm.trans h⟩
      · rcases eq_or_ne i j with rfl | hij
        · rw [h2]
          exact exists_homMk_eqToHom_comp (P := obj k θ D) (Q := obj k θ Y) k θ T hR hB.symm
        · rw [(h3 i hij).2]
          exact exists_homMk_eq_eqToHom k θ _
    | zero A B =>
      intro P Q f hA hB hg _
      subst hA hB
      rw [← Function.update_eq_self j f, hg]
      simpa using zero f j
    | add g g' hg₁ hg₂ =>
      intro P Q f hA hB hg hf
      subst hA hB
      rw [← Function.update_eq_self j f, hg]
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hg ⊢
      exact add f j g g'
        (hg₁ _ rfl rfl (by simp) fun i hi hi' => by simpa [hi] using hf i hi hi')
        (hg₂ _ rfl rfl (by simp) fun i hi hi' => by simpa [hi] using hf i hi hi')
    | smul a g hg₁ =>
      intro P Q f hA hB hg hf
      subst hA hB
      rw [← Function.update_eq_self j f, hg]
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hg ⊢
      exact smul f j a g (hg₁ _ rfl rfl (by simp) fun i hi hi' => by simpa [hi] using hf i hi hi')

end Induction

section Functor

/-- Juxtaposition over a finite family as a map on morphisms: it respects identities and
composition, has the prescribed values on diagrams and is linear in each variable. -/
theorem exists_juxtaposeFamily_map : ∀ {n : ℕ} {V : Fin n → Opens M} {U : Opens M}
    (hle : ∀ i, V i ≤ U) (hdisj : Pairwise fun i j => Disjoint (V i : Set M) (V j)),
    ∃ m : ∀ P Q : ∀ i, SkeinCat k θ (V i), (P ⟶ Q) →
        (obj k θ (SurfaceBoundary.juxtaposeFamily hle hdisj fun i => boundary k θ (P i)) ⟶
          obj k θ (SurfaceBoundary.juxtaposeFamily hle hdisj fun i => boundary k θ (Q i))),
      (∀ P, m P P (𝟙 P) = 𝟙 _) ∧
      (∀ {P Q R} (f : P ⟶ Q) (g : Q ⟶ R), m P R (f ≫ g) = m P Q f ≫ m Q R g) ∧
      (∀ {X Y : ∀ i, SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) (V i) C}
        (T : ∀ i, SurfaceDiagram (V i) (X i) (Y i))
        (D : SurfaceDiagram U (SurfaceBoundary.juxtaposeFamily hle hdisj X)
          (SurfaceBoundary.juxtaposeFamily hle hdisj Y)),
        D.figure = (⨆ i, (T i).figure) →
          m (fun i => obj k θ (X i)) (fun i => obj k θ (Y i)) (fun i => homMk k θ (T i)) =
            homMk k θ D) ∧
      (∀ {P Q} (f : P ⟶ Q) (j : Fin n) (g g' : P j ⟶ Q j),
        m P Q (Function.update f j (g + g')) =
          m P Q (Function.update f j g) + m P Q (Function.update f j g')) ∧
      (∀ {P Q} (f : P ⟶ Q) (j : Fin n) (a : k) (g : P j ⟶ Q j),
        m P Q (Function.update f j (a • g)) = a • m P Q (Function.update f j g))
  | 0, V, U, hle, hdisj => by
    refine ⟨fun P Q _ => eqToHom (congrArg (obj k θ)
        (SurfaceBoundary.ext_pts (iUnion_congr fun i => i.elim0))),
      fun P => eqToHom_refl _ rfl, fun f g => (eqToHom_trans _ _).symm, ?_,
      fun f j => j.elim0, fun f j => j.elim0⟩
    intro X Y T D hD
    obtain rfl : X = Y := funext fun i => i.elim0
    refine (homMk_eq_id k θ (hD.trans ?_)).symm
    rw [SurfaceBoundary.cylinder_juxtaposeFamily, iSup_of_empty, iSup_of_empty]
  | n + 1, V, U, hle, hdisj => by
    let W : Opens M := ⨆ i : Fin n, V i.succ
    have hW : W ≤ U := iSup_le fun i => hle i.succ
    have hVW : Disjoint (V 0 : Set M) W := by
      rw [show (W : Set M) = ⋃ i : Fin n, (V i.succ : Set M) from Opens.coe_iSup _]
      exact disjoint_iUnion_right.2 fun i => hdisj (Fin.succ_ne_zero i).symm
    have hle' : ∀ i : Fin n, V i.succ ≤ W := fun i => le_iSup (fun i : Fin n => V i.succ) i
    have hdisj' : Pairwise fun i j : Fin n => Disjoint (V i.succ : Set M) (V j.succ) :=
      hdisj.comp_of_injective (Fin.succ_injective n)
    obtain ⟨m, hid, hcomp, hmap, hadd, hsmul⟩ :=
      exists_juxtaposeFamily_map (V := fun i => V i.succ) hle' hdisj'
    have e : ∀ X : ∀ i, SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) (V i) C,
        (X 0).juxtapose (hle 0) hW hVW
            (SurfaceBoundary.juxtaposeFamily hle' hdisj' fun i => X i.succ) =
          SurfaceBoundary.juxtaposeFamily hle hdisj X :=
      fun X => SurfaceBoundary.ext_pts (iSup_fin_succ fun i => (X i).pts).symm
    have eo : ∀ P : ∀ i, SkeinCat k θ (V i),
        (juxtapose k θ (hle 0) hW hVW).obj (P 0,
          obj k θ (SurfaceBoundary.juxtaposeFamily hle' hdisj'
            fun i => boundary k θ (P i.succ))) =
          obj k θ (SurfaceBoundary.juxtaposeFamily hle hdisj fun i => boundary k θ (P i)) :=
      fun P => congrArg (obj k θ) (e fun i => boundary k θ (P i))
    refine ⟨fun P Q f =>
      eqToHom (eo P).symm ≫
        (juxtapose k θ (hle 0) hW hVW).map (Prod.mkHom (f 0)
          (m (fun i => P i.succ) (fun i => Q i.succ) fun i => f i.succ) :
            (P 0, obj k θ (SurfaceBoundary.juxtaposeFamily hle' hdisj'
              fun i => boundary k θ (P i.succ))) ⟶
            (Q 0, obj k θ (SurfaceBoundary.juxtaposeFamily hle' hdisj'
              fun i => boundary k θ (Q i.succ)))) ≫
        eqToHom (eo Q),
      fun P => ?_, fun {P Q R} f g => ?_, ?_, fun {P Q} f j g g' => ?_,
      fun {P Q} f j a g => ?_⟩
    · dsimp only [Pi.id_apply]
      rw [show m (fun i => P i.succ) (fun i => P i.succ) (fun i => 𝟙 (P i.succ)) = 𝟙 _ from hid _]
      refine (whisker_eq _ (eq_whisker ((juxtapose k θ (hle 0) hW hVW).map_id
        (P 0, obj k θ (SurfaceBoundary.juxtaposeFamily hle' hdisj'
          fun i => boundary k θ (P i.succ)))) _)).trans ?_
      simp
    · dsimp only [Pi.comp_apply]
      rw [show m (fun i => P i.succ) (fun i => R i.succ) (fun i => f i.succ ≫ g i.succ) = _ from
        hcomp (fun i => f i.succ) (fun i => g i.succ)]
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      rw [← (juxtapose k θ (hle 0) hW hVW).map_comp_assoc]
      rfl
    · intro X Y T D hD
      obtain ⟨D', hD'⟩ := SurfaceDiagram.exists_figure_iSup hle' hdisj' fun i => T i.succ
      refine Eq.trans (whisker_eq _ (eq_whisker ((congrArg
        (fun u => (juxtapose k θ (hle 0) hW hVW).map
          (Prod.mkHom (homMk k θ (T 0)) u :
            (obj k θ (X 0), obj k θ _) ⟶ (obj k θ (Y 0), obj k θ _)))
        (hmap (fun i => T i.succ) D' hD')).trans
          (juxtapose_map_homMk k θ (hle 0) hW hVW (T 0) D')) _))
        (eqToHom_comp_homMk_comp_eqToHom k θ (e X).symm (e Y) ?_)
      rw [SurfaceDiagram.figure_juxtapose, hD', hD, iSup_fin_succ fun i => (T i).figure]
    · refine Fin.cases (fun g g' => ?_) (fun j g g' => ?_) j g g'
      · have h : ∀ g : P 0 ⟶ Q 0,
            (fun i : Fin n => Function.update f 0 g i.succ) = fun i : Fin n => f i.succ :=
          fun g => funext fun i => Function.update_of_ne (Fin.succ_ne_zero i) _ _
        simp only [Function.update_self, h, juxtapose_map_add_left, Preadditive.add_comp,
          Preadditive.comp_add]
      · have h : ∀ g : P j.succ ⟶ Q j.succ, (fun i : Fin n => Function.update f j.succ g i.succ) =
            Function.update (fun i : Fin n => f i.succ) j g :=
          fun g => Function.update_comp_eq_of_injective' f (Fin.succ_injective n) j g
        simp only [Function.update_of_ne (Fin.succ_ne_zero j).symm, h, hadd,
          juxtapose_map_add_right, Preadditive.add_comp, Preadditive.comp_add]
    · refine Fin.cases (fun g => ?_) (fun j g => ?_) j g
      · have h : ∀ g : P 0 ⟶ Q 0,
            (fun i : Fin n => Function.update f 0 g i.succ) = fun i : Fin n => f i.succ :=
          fun g => funext fun i => Function.update_of_ne (Fin.succ_ne_zero i) _ _
        simp only [Function.update_self, h, juxtapose_map_smul_left, Linear.smul_comp,
          Linear.comp_smul]
      · have h : ∀ g : P j.succ ⟶ Q j.succ, (fun i : Fin n => Function.update f j.succ g i.succ) =
            Function.update (fun i : Fin n => f i.succ) j g :=
          fun g => Function.update_comp_eq_of_injective' f (Fin.succ_injective n) j g
        simp only [Function.update_of_ne (Fin.succ_ne_zero j).symm, h, hsmul,
          juxtapose_map_smul_right, Linear.smul_comp, Linear.comp_smul]

variable {n : ℕ} {V : Fin n → Opens M} {U : Opens M} (hle : ∀ i, V i ≤ U)
  (hdisj : Pairwise fun i j => Disjoint (V i : Set M) (V j))

/-- **Juxtaposition of a family.** The functor that places objects and morphisms of the skein
categories of pairwise disjoint pieces beside each other. -/
def juxtaposeFamily : (∀ i, SkeinCat k θ (V i)) ⥤ SkeinCat k θ U where
  obj P := obj k θ (SurfaceBoundary.juxtaposeFamily hle hdisj fun i => boundary k θ (P i))
  map {P Q} f := (exists_juxtaposeFamily_map k θ hle hdisj).choose P Q f
  map_id := (exists_juxtaposeFamily_map k θ hle hdisj).choose_spec.1
  map_comp := (exists_juxtaposeFamily_map k θ hle hdisj).choose_spec.2.1

/-- The value of juxtaposition of a family on boundaries. -/
theorem juxtaposeFamily_obj (X : ∀ i, SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) (V i) C) :
    (juxtaposeFamily k θ hle hdisj).obj (fun i => obj k θ (X i)) =
      obj k θ (SurfaceBoundary.juxtaposeFamily hle hdisj X) :=
  rfl

/-- The value of juxtaposition of a family on diagrams is any diagram with the union of their
figures. -/
theorem juxtaposeFamily_map_homMk {X Y : ∀ i, SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) (V i) C}
    (T : ∀ i, SurfaceDiagram (V i) (X i) (Y i))
    {D : SurfaceDiagram U (SurfaceBoundary.juxtaposeFamily hle hdisj X)
      (SurfaceBoundary.juxtaposeFamily hle hdisj Y)} (hD : D.figure = ⨆ i, (T i).figure) :
    (juxtaposeFamily k θ hle hdisj).map (fun i => homMk k θ (T i) :
        (fun i => obj k θ (X i)) ⟶ fun i => obj k θ (Y i)) = homMk k θ D :=
  (exists_juxtaposeFamily_map k θ hle hdisj).choose_spec.2.2.1 T D hD

/-- Juxtaposition of a family is linear in each variable. -/
theorem isMultilinear_juxtaposeFamily : (juxtaposeFamily k θ hle hdisj).IsSlotwiseLinear k where
  map_update_add := (exists_juxtaposeFamily_map k θ hle hdisj).choose_spec.2.2.2.1
  map_update_smul := (exists_juxtaposeFamily_map k θ hle hdisj).choose_spec.2.2.2.2

end Functor

end SkeinCat

end RibbonGraphB

end
