/-
The nerve of a closed class of invertible bimodule categories is a Kan complex.
-/
import Canon.Lemmas.TensorCat.Picard.Nerve.FromSubcomplex
import Canon.Lemmas.TensorCat.Picard.Nerve.SquarePentagon
import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex

/-!
# The nerve is a Kan complex

Horns of dimension one are filled by a degenerate edge, of dimension two by choosing the missing
object, of dimension three the missing composite so that the square commutes, of dimension four
the missing associativity isomorphism so that the pentagon holds; in dimension five the missing
pentagon follows from the others, and above nothing is missing.

* `TensorCat.BimodClass.kanComplex_sSet`: the nerve of a closed presented class is Kan.
* `TensorCat.kanComplex_brauerPicardSSet`: so is the nerve of the Brauer–Picard 2-group.
* `TensorCat.BimodClass.exists_simplex_edge`: any object joins any two vertices;
  `TensorCat.BimodClass.exists_edge_δ_eq`, `TensorCat.BimodClass.exists_δ_eq` are the same for the
  simplicial set.
-/

noncomputable section

namespace TensorCat.BimodClass

open CategoryTheory CategoryTheory.Limits MonoidalCategory Simplicial Opposite FinBimodCat

universe w t v₁ u₁

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k}
  {S : BimodClass.{w, w, w + 1, t} k C}
variable {P : Type u₁} [Category.{v₁} P] [MonoidalCategory P] [IsCategoricalGroup P]

namespace GroupPresentation

variable (pres : S.GroupPresentation P)

theorem nonempty_iso_name (X : P) : Nonempty (pres.name (pres.obj X) ≅ X) := by
  obtain ⟨f, -⟩ := pres.map_surjective (X := pres.name (pres.obj X)) (Y := X)
    (pres.nameHom (pres.obj X)) (pres.isEquiv_nameHom _)
  exact ⟨asIso f⟩

theorem exists_hom_target (A B : S.Obj) :
    ∃ M, Nonempty (pres.name A ⊗ pres.name B ⟶ pres.name M) := by
  obtain ⟨e⟩ := pres.nonempty_iso_name (pres.name A ⊗ pres.name B)
  exact ⟨_, ⟨e.inv⟩⟩

theorem exists_hom_right_factor (A B : S.Obj) :
    ∃ M, Nonempty (pres.name A ⊗ pres.name M ⟶ pres.name B) := by
  obtain ⟨Y, ⟨e₁⟩, -⟩ := IsCategoricalGroup.exists_tensorInverse (pres.name A)
  obtain ⟨e⟩ := pres.nonempty_iso_name (Y ⊗ pres.name B)
  exact ⟨_, ⟨pres.name A ◁ e.hom ≫ (α_ _ _ _).inv ≫ e₁.hom ▷ pres.name B ≫ (λ_ _).hom⟩⟩

theorem exists_hom_left_factor (A B : S.Obj) :
    ∃ M, Nonempty (pres.name M ⊗ pres.name A ⟶ pres.name B) := by
  obtain ⟨Y, -, ⟨e₂⟩⟩ := IsCategoricalGroup.exists_tensorInverse (pres.name A)
  obtain ⟨e⟩ := pres.nonempty_iso_name (pres.name B ⊗ Y)
  exact ⟨_, ⟨e.hom ▷ pres.name A ≫ (α_ _ _ _).hom ≫ pres.name B ◁ e₂.hom ≫ (ρ_ _).hom⟩⟩

end GroupPresentation

section Solve

variable {X₀₁ X₀₂ X₀₃ X₁₂ X₁₃ X₂₃ : P}

theorem exists_square_face₀ (a : X₀₁ ⊗ X₁₂ ⟶ X₀₂) (d : X₀₂ ⊗ X₂₃ ⟶ X₀₃)
    (b : X₀₁ ⊗ X₁₃ ⟶ X₀₃) :
    ∃ g : X₁₂ ⊗ X₂₃ ⟶ X₁₃, a ▷ X₂₃ ≫ d = (α_ _ _ _).hom ≫ X₀₁ ◁ g ≫ b := by
  refine ⟨(tensorLeft X₀₁).preimage ((α_ _ _ _).inv ≫ a ▷ X₂₃ ≫ d ≫ inv b), ?_⟩
  have h := (tensorLeft X₀₁).map_preimage ((α_ _ _ _).inv ≫ a ▷ X₂₃ ≫ d ≫ inv b)
  simp only [curriedTensor_obj_map] at h
  simp [h]

theorem exists_square_face₁ (a : X₀₁ ⊗ X₁₂ ⟶ X₀₂) (g : X₁₂ ⊗ X₂₃ ⟶ X₁₃)
    (b : X₀₁ ⊗ X₁₃ ⟶ X₀₃) :
    ∃ d : X₀₂ ⊗ X₂₃ ⟶ X₀₃, a ▷ X₂₃ ≫ d = (α_ _ _ _).hom ≫ X₀₁ ◁ g ≫ b :=
  ⟨inv (a ▷ X₂₃) ≫ (α_ _ _ _).hom ≫ X₀₁ ◁ g ≫ b, by simp⟩

theorem exists_square_face₂ (a : X₀₁ ⊗ X₁₂ ⟶ X₀₂) (g : X₁₂ ⊗ X₂₃ ⟶ X₁₃)
    (d : X₀₂ ⊗ X₂₃ ⟶ X₀₃) :
    ∃ b : X₀₁ ⊗ X₁₃ ⟶ X₀₃, a ▷ X₂₃ ≫ d = (α_ _ _ _).hom ≫ X₀₁ ◁ g ≫ b :=
  ⟨inv (X₀₁ ◁ g) ≫ (α_ _ _ _).inv ≫ a ▷ X₂₃ ≫ d, by simp⟩

theorem exists_square_face₃ (g : X₁₂ ⊗ X₂₃ ⟶ X₁₃) (d : X₀₂ ⊗ X₂₃ ⟶ X₀₃)
    (b : X₀₁ ⊗ X₁₃ ⟶ X₀₃) :
    ∃ a : X₀₁ ⊗ X₁₂ ⟶ X₀₂, a ▷ X₂₃ ≫ d = (α_ _ _ _).hom ≫ X₀₁ ◁ g ≫ b := by
  refine ⟨(tensorRight X₂₃).preimage ((α_ _ _ _).hom ≫ X₀₁ ◁ g ≫ b ≫ inv d), ?_⟩
  have h := (tensorRight X₂₃).map_preimage ((α_ _ _ _).hom ≫ X₀₁ ◁ g ≫ b ≫ inv d)
  simp only [Functor.flip_obj_map, curriedTensor_map_app] at h
  simp [h]

end Solve

namespace PartialSimplex

variable {ι : Type} [LinearOrder ι] {Q : PartialSimplex S ι} {e : ∀ i j : ι, i ≤ j → S.Obj}

omit [IsCategoricalGroup P] in
/-- Some composite is given on a triple on which the simplex is given. -/
theorem nonempty_hom_of_mem (pres : S.GroupPresentation P)
    (he : Q.EdgesExtend e) {a b c : ι} (p : a ≤ b) (q : b ≤ c) (hm : Q.Mem (tripleMap p q)) :
    Nonempty (pres.name (e a b p) ⊗ pres.name (e b c q) ⟶ pres.name (e a c (p.trans q))) := by
  have h : ∃ T : Composite (S.toBimod ((Q.simplex _ hm).edge 0 1 (by decide)))
      (S.toBimod ((Q.simplex _ hm).edge 1 2 (by decide)))
      (S.toBimod ((Q.simplex _ hm).edge 0 2 (by decide))), S.IsComposite T :=
    ⟨_, (Q.simplex _ hm).triangle_isComposite (i := 0) (j := 1) (l := 2) (by decide) (by decide)⟩
  rw [he _ hm 0 1 (by decide), he _ hm 1 2 (by decide), he _ hm 0 2 (by decide)] at h
  obtain ⟨T, hT⟩ := h
  exact ⟨pres.compositeClass hT⟩

omit [IsCategoricalGroup P] in
/-- Two frames that extend have the same composites where the simplex is given. -/
theorem triangle_eq_of_mem
    {s s' : ∀ {i j l : ι} (p : i ≤ j) (q : j ≤ l),
      Composite (S.toBimod (e i j p)) (S.toBimod (e j l q)) (S.toBimod (e i l (p.trans q)))}
    (hs : Q.FrameExtends ⟨e, s⟩) (hs' : Q.FrameExtends ⟨e, s'⟩) {a b c : ι} (p : a ≤ b)
    (q : b ≤ c) (hm : Q.Mem (tripleMap p q)) : s p q = s' p q :=
  eq_of_heq (heq_frame_triangle ((hs _ hm).trans (hs' _ hm).symm) (i := 0) (j := 1) (l := 2)
    (by decide) (by decide))

/-- A unital frame with a given morphism on the only new strictly increasing triple. -/
theorem exists_frame_of_triple (hv : Q.HasVertices)
    (pres : S.GroupPresentation P) (he : Q.EdgesExtend e) {a b c : ι} (p : a < b) (q : b < c)
    (hm : ¬ Q.Mem (tripleMap p.le q.le))
    (huniq : ∀ {i j l : ι} (p' : i < j) (q' : j < l), ¬ Q.Mem (tripleMap p'.le q'.le) →
      i = a ∧ j = b ∧ l = c)
    (f : pres.name (e a b p.le) ⊗ pres.name (e b c q.le) ⟶
      pres.name (e a c (p.le.trans q.le))) :
    ∃ (s : ∀ {i j l : ι} (p : i ≤ j) (q : j ≤ l),
        Composite (S.toBimod (e i j p)) (S.toBimod (e j l q)) (S.toBimod (e i l (p.trans q))))
      (hx : (SimplexFrame.mk e s).IsAllowed),
      Q.FrameExtends ⟨e, s⟩ ∧ (SimplexFrame.mk e s).IsUnital hx pres ∧
        pres.compositeClass (hx p.le q.le) = f := by
  obtain ⟨c₁, hc₁, hf⟩ := pres.exists_compositeClass_eq f
  obtain ⟨s, hx, hs, hu, hc⟩ := exists_unital_frame hv pres e he
    (fun {i j l} p' q' hm' =>
      cast (by obtain ⟨rfl, rfl, rfl⟩ := huniq p' q' hm'; rfl) c₁)
    (fun {i j l} p' q' hm' => by obtain ⟨rfl, rfl, rfl⟩ := huniq p' q' hm'; exact hc₁)
  exact ⟨s, hx, hs, hu,
    (GroupPresentation.compositeClass_congr (hc p q hm) (hx p.le q.le) hc₁).trans hf⟩

end PartialSimplex

open PartialSimplex

section Horn

variable [IsAlgClosed k] [Simple (𝟙_ C.carrier)]


/-- The completion when frame, squares and pentagons are settled. -/
theorem exists_extends_of_frame {ι : Type} [LinearOrder ι] {Q : PartialSimplex S ι}
    {x : SimplexFrame S ι} {hx : x.IsAllowed} {pres : S.GroupPresentation P} (hv : Q.HasVertices)
    (hu : x.IsUnital hx pres) (hf : Q.FrameExtends x)
    (hsq : ∀ {i j l m : ι} (p : i < j) (q : j < l) (r : l < m),
      ¬ Q.Mem (quadMap p.le q.le r.le) → x.Square hx pres p.le q.le r.le)
    (hpent : ∀ {i j l m n : ι} (p : i < j) (q : j < l) (r : l < m) (s : m < n),
      ¬ Q.Mem (quintMap p.le q.le r.le s.le) → False) :
    ∃ z : S.Simplex ι, Q.Extends z := by
  obtain ⟨y, rfl, hy⟩ := exists_preExtends_of_square hx hu hf hsq
  obtain ⟨z, hz, -⟩ := exists_extends_of_defect hv hy hx
    fun p q r s hm => (hpent p q r s hm).elim
  exact ⟨z, hz⟩

theorem exists_extends_horn₂ (pres : S.GroupPresentation P) {i : Fin 3}
    (g : (Λ[2, i] : SSet.{max t (w + 1)}) ⟶ S.sSet) :
    ∃ z, (ofHom g).Extends z := by
  have hv := hasVertices_ofHom_horn g le_rfl
  obtain ⟨e, he, -⟩ := (ofHom g).exists_edgesExtend fun _ _ _ => pres.obj (𝟙_ P)
  have keep : ∀ {e' : ∀ a b : Fin 3, a ≤ b → S.Obj}, (ofHom g).EdgesExtend e' →
      ∀ {a b : Fin 3} (p : a ≤ b) (j : Fin 3), j ≠ i → (∀ s, ![a, b] s ≠ j) →
        e' a b p = e a b p := fun he' a b p j hj hs =>
    (he' (pairMap p) ((mem_ofHom_horn_iff g _).2 ⟨j, hj, hs⟩) 0 1 (by decide)).symm.trans
      (he (pairMap p) ((mem_ofHom_horn_iff g _).2 ⟨j, hj, hs⟩) 0 1 (by decide))
  have uniq : ∀ a b c : Fin 3, a < b → b < c → a = 0 ∧ b = 1 ∧ c = 2 := by decide
  have main : ∀ (e' : ∀ a b : Fin 3, a ≤ b → S.Obj), (ofHom g).EdgesExtend e' →
      Nonempty (pres.name (e' 0 1 (by decide)) ⊗ pres.name (e' 1 2 (by decide)) ⟶
        pres.name (e' 0 2 (by decide))) → ∃ z, (ofHom g).Extends z := fun e' he' ⟨f⟩ => by
    obtain ⟨s, hx, hs, hu, -⟩ := exists_frame_of_triple hv pres he' (a := (0 : Fin 3)) (b :=
      1) (c := 2)
      (by decide) (by decide) (fun hm => by
        obtain ⟨j, -, hj⟩ := (mem_ofHom_horn_iff g _).1 hm
        exact hj j (by fin_cases j <;> rfl))
      (fun p q _ => uniq _ _ _ p q) f
    exact exists_extends_of_frame (hx := hx) hv hu hs (fun {a b c d : Fin 3} p q r _ => by omega)
      (fun {a b c d o : Fin 3} p q r s _ => by omega)
  fin_cases i
  · obtain ⟨M, ⟨f⟩⟩ := pres.exists_hom_right_factor (e 0 1 (by decide)) (e 0 2 (by decide))
    obtain ⟨e', he', hM⟩ := (ofHom g).exists_edgesExtend fun _ _ _ => M
    refine main e' he' ?_
    rw [keep he' (show (0 : Fin 3) ≤ 1 by decide) 2 (by decide) (by decide),
      keep he' (show (0 : Fin 3) ≤ 2 by decide) 1 (by decide) (by decide),
      hM 1 2 (by decide) (by rw [mem_ofHom_horn_iff]; decide)]
    exact ⟨f⟩
  · obtain ⟨M, ⟨f⟩⟩ := pres.exists_hom_target (e 0 1 (by decide)) (e 1 2 (by decide))
    obtain ⟨e', he', hM⟩ := (ofHom g).exists_edgesExtend fun _ _ _ => M
    refine main e' he' ?_
    rw [keep he' (show (0 : Fin 3) ≤ 1 by decide) 2 (by decide) (by decide),
      keep he' (show (1 : Fin 3) ≤ 2 by decide) 0 (by decide) (by decide),
      hM 0 2 (by decide) (by rw [mem_ofHom_horn_iff]; decide)]
    exact ⟨f⟩
  · obtain ⟨M, ⟨f⟩⟩ := pres.exists_hom_left_factor (e 1 2 (by decide)) (e 0 2 (by decide))
    obtain ⟨e', he', hM⟩ := (ofHom g).exists_edgesExtend fun _ _ _ => M
    refine main e' he' ?_
    rw [keep he' (show (1 : Fin 3) ≤ 2 by decide) 0 (by decide) (by decide),
      keep he' (show (0 : Fin 3) ≤ 2 by decide) 1 (by decide) (by decide),
      hM 0 1 (by decide) (by rw [mem_ofHom_horn_iff]; decide)]
    exact ⟨f⟩

theorem exists_extends_horn₃ (pres : S.GroupPresentation P) {i : Fin 4}
    (g : (Λ[3, i] : SSet.{max t (w + 1)}) ⟶ S.sSet) :
    ∃ z, (ofHom g).Extends z := by
  have hv := hasVertices_ofHom_horn g (by decide)
  obtain ⟨e, he, -⟩ := (ofHom g).exists_edgesExtend fun _ _ _ => pres.obj (𝟙_ P)
  have hT : ∀ {a b c : Fin 4} (p : a ≤ b) (q : b ≤ c) (j : Fin 4), j ≠ i →
      (∀ s, ![a, b, c] s ≠ j) → (ofHom g).Mem (tripleMap p q) := fun _ _ j hj hs =>
    (mem_ofHom_horn_iff g _).2 ⟨j, hj, hs⟩
  have only : ∀ {a b c : Fin 4} (p : a < b) (q : b < c),
      ¬ (ofHom g).Mem (tripleMap p.le q.le) → ∀ j, j ≠ i → j = a ∨ j = b ∨ j = c := by
    intro a b c p q hm j hj
    by_contra h
    exact hm (hT p.le q.le j hj (by simp only [not_or] at h; intro s; fin_cases s <;>
      simp [Ne.symm h.1, Ne.symm h.2.1, Ne.symm h.2.2]))
  have hom : ∀ (a b c : Fin 4) (h : a ≤ b ∧ b ≤ c) (j : Fin 4), j ≠ i →
      (∀ s, ![a, b, c] s ≠ j) → Nonempty (pres.name (e a b h.1) ⊗ pres.name (e b c h.2) ⟶
        pres.name (e a c (h.1.trans h.2))) := fun a b c h j hj hs =>
    nonempty_hom_of_mem pres he h.1 h.2 (hT h.1 h.2 j hj hs)
  have step : ∀ (a b c : Fin 4) (p : a < b) (q : b < c),
      ¬ (ofHom g).Mem (tripleMap p.le q.le) →
      (∀ x y z : Fin 4, x < y → y < z →
        (∀ j, j ≠ i → j = x ∨ j = y ∨ j = z) → x = a ∧ y = b ∧ z = c) →
      Nonempty (pres.name (e a b p.le) ⊗ pres.name (e b c q.le) ⟶
        pres.name (e a c (p.le.trans q.le))) →
      (∀ (t₀ : ∀ {x y z : Fin 4} (p : x ≤ y) (q : y ≤ z),
          Composite (S.toBimod (e x y p)) (S.toBimod (e y z q)) (S.toBimod (e x z (p.trans q))))
        (hx₀ : (SimplexFrame.mk e t₀).IsAllowed), ∃ f : pres.name (e a b p.le) ⊗
          pres.name (e b c q.le) ⟶ pres.name (e a c (p.le.trans q.le)),
        ∀ (t : ∀ {x y z : Fin 4} (p : x ≤ y)
          (q : y ≤ z), Composite (S.toBimod (e x y p)) (S.toBimod (e y z q))
            (S.toBimod (e x z (p.trans q)))) (hx : (SimplexFrame.mk e t).IsAllowed),
          (∀ (x y z : Fin 4) (h : x ≤ y ∧ y ≤ z) (j : Fin 4), j ≠ i → (∀ s, ![x, y, z] s ≠ j) →
            pres.compositeClass (hx h.1 h.2) = pres.compositeClass (hx₀ h.1 h.2)) →
          pres.compositeClass (hx p.le q.le) = f →
          (SimplexFrame.mk e t).Square hx pres (i := 0) (j := 1) (l := 2) (m := 3) (by decide)
            (by decide) (by decide)) →
      ∃ z, (ofHom g).Extends z := by
    intro a b c p q hm hq ⟨f₀⟩ solve
    have huniq : ∀ {x y z : Fin 4} (p' : x < y) (q' : y < z),
        ¬ (ofHom g).Mem (tripleMap p'.le q'.le) → x = a ∧ y = b ∧ z = c :=
      fun {x y z} p' q' h => hq x y z p' q' (only p' q' h)
    obtain ⟨t₀, hx₀, ht₀, -, -⟩ := exists_frame_of_triple hv pres he p q hm huniq f₀
    obtain ⟨f, hf⟩ := solve t₀ hx₀
    obtain ⟨t, hx, ht, hu, hc⟩ := exists_frame_of_triple hv pres he p q hm huniq f
    refine exists_extends_of_frame (hx := hx) hv hu ht (fun {a b c d : Fin 4} p q r _ => ?_)
      (fun {a b c d o : Fin 4} p q r s _ => by omega)
    obtain ⟨rfl, rfl, rfl, rfl⟩ : a = 0 ∧ b = 1 ∧ c = 2 ∧ d = 3 := by omega
    exact hf t hx (fun x y z h j hj hs => GroupPresentation.compositeClass_congr
      (triangle_eq_of_mem ht ht₀ h.1 h.2 (hT h.1 h.2 j hj hs)) _ _) hc
  fin_cases i
  · refine step 1 2 3 (by decide) (by decide) (by rw [mem_ofHom_horn_iff]; decide)
      (by decide) ?_ fun t₀ hx₀ => ?_
    · obtain ⟨u0⟩ := hom 0 1 2 (by decide) 3 (by decide) (by decide)
      obtain ⟨u1⟩ := hom 0 2 3 (by decide) 1 (by decide) (by decide)
      obtain ⟨u2⟩ := hom 0 1 3 (by decide) 2 (by decide) (by decide)
      exact ⟨(exists_square_face₀ u0 u1 u2).choose⟩
    · obtain ⟨f, hf⟩ := exists_square_face₀
        (pres.compositeClass (hx₀ (i := 0) (j := 1) (l := 2) (by decide) (by decide)))
        (pres.compositeClass (hx₀ (i := 0) (j := 2) (l := 3) (by decide) (by decide)))
        (pres.compositeClass (hx₀ (i := 0) (j := 1) (l := 3) (by decide) (by decide)))
      refine ⟨f, fun t hx same hc => ?_⟩
      unfold SimplexFrame.Square SimplexFrame.cls
      rw [hc,
        same 0 1 2 (by decide) 3 (by decide) (by decide),
        same 0 2 3 (by decide) 1 (by decide) (by decide),
        same 0 1 3 (by decide) 2 (by decide) (by decide)]
      exact hf
  · refine step 0 2 3 (by decide) (by decide) (by rw [mem_ofHom_horn_iff]; decide)
      (by decide) ?_ fun t₀ hx₀ => ?_
    · obtain ⟨u0⟩ := hom 0 1 2 (by decide) 3 (by decide) (by decide)
      obtain ⟨u1⟩ := hom 1 2 3 (by decide) 0 (by decide) (by decide)
      obtain ⟨u2⟩ := hom 0 1 3 (by decide) 2 (by decide) (by decide)
      exact ⟨(exists_square_face₁ u0 u1 u2).choose⟩
    · obtain ⟨f, hf⟩ := exists_square_face₁
        (pres.compositeClass (hx₀ (i := 0) (j := 1) (l := 2) (by decide) (by decide)))
        (pres.compositeClass (hx₀ (i := 1) (j := 2) (l := 3) (by decide) (by decide)))
        (pres.compositeClass (hx₀ (i := 0) (j := 1) (l := 3) (by decide) (by decide)))
      refine ⟨f, fun t hx same hc => ?_⟩
      unfold SimplexFrame.Square SimplexFrame.cls
      rw [hc,
        same 0 1 2 (by decide) 3 (by decide) (by decide),
        same 1 2 3 (by decide) 0 (by decide) (by decide),
        same 0 1 3 (by decide) 2 (by decide) (by decide)]
      exact hf
  · refine step 0 1 3 (by decide) (by decide) (by rw [mem_ofHom_horn_iff]; decide)
      (by decide) ?_ fun t₀ hx₀ => ?_
    · obtain ⟨u0⟩ := hom 0 1 2 (by decide) 3 (by decide) (by decide)
      obtain ⟨u1⟩ := hom 1 2 3 (by decide) 0 (by decide) (by decide)
      obtain ⟨u2⟩ := hom 0 2 3 (by decide) 1 (by decide) (by decide)
      exact ⟨(exists_square_face₂ u0 u1 u2).choose⟩
    · obtain ⟨f, hf⟩ := exists_square_face₂
        (pres.compositeClass (hx₀ (i := 0) (j := 1) (l := 2) (by decide) (by decide)))
        (pres.compositeClass (hx₀ (i := 1) (j := 2) (l := 3) (by decide) (by decide)))
        (pres.compositeClass (hx₀ (i := 0) (j := 2) (l := 3) (by decide) (by decide)))
      refine ⟨f, fun t hx same hc => ?_⟩
      unfold SimplexFrame.Square SimplexFrame.cls
      rw [hc,
        same 0 1 2 (by decide) 3 (by decide) (by decide),
        same 1 2 3 (by decide) 0 (by decide) (by decide),
        same 0 2 3 (by decide) 1 (by decide) (by decide)]
      exact hf
  · refine step 0 1 2 (by decide) (by decide) (by rw [mem_ofHom_horn_iff]; decide)
      (by decide) ?_ fun t₀ hx₀ => ?_
    · obtain ⟨u0⟩ := hom 1 2 3 (by decide) 0 (by decide) (by decide)
      obtain ⟨u1⟩ := hom 0 2 3 (by decide) 1 (by decide) (by decide)
      obtain ⟨u2⟩ := hom 0 1 3 (by decide) 2 (by decide) (by decide)
      exact ⟨(exists_square_face₃ u0 u1 u2).choose⟩
    · obtain ⟨f, hf⟩ := exists_square_face₃
        (pres.compositeClass (hx₀ (i := 1) (j := 2) (l := 3) (by decide) (by decide)))
        (pres.compositeClass (hx₀ (i := 0) (j := 2) (l := 3) (by decide) (by decide)))
        (pres.compositeClass (hx₀ (i := 0) (j := 1) (l := 3) (by decide) (by decide)))
      refine ⟨f, fun t hx same hc => ?_⟩
      unfold SimplexFrame.Square SimplexFrame.cls
      rw [hc,
        same 1 2 3 (by decide) 0 (by decide) (by decide),
        same 0 2 3 (by decide) 1 (by decide) (by decide),
        same 0 1 3 (by decide) 2 (by decide) (by decide)]
      exact hf

theorem exists_extends_horn₄ (pres : S.GroupPresentation P) {i : Fin 5}
    (g : (Λ[4, i] : SSet.{max t (w + 1)}) ⟶ S.sSet) :
    ∃ z, (ofHom g).Extends z := by
  have hv := hasVertices_ofHom_horn g (by decide)
  obtain ⟨e, he, -⟩ := (ofHom g).exists_edgesExtend fun _ _ _ => pres.obj (𝟙_ P)
  have hT : ∀ {a b c : Fin 5} (p : a ≤ b) (q : b ≤ c), (ofHom g).Mem (tripleMap p q) :=
    fun {a b c} p q => by
      obtain ⟨j, -, hj⟩ : ∃ j ∈ Finset.univ, j ∉ ({i, a, b, c} : Finset (Fin 5)) :=
        Finset.exists_mem_notMem_of_card_lt_card (by
          have := Finset.card_le_four (a := i) (b := a) (c := b) (d := c)
          rw [Finset.card_fin]
          omega)
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      exact (mem_ofHom_horn_iff g _).2 ⟨j, hj.1, fun s => by
        fin_cases s <;> simp [tripleMap, Ne.symm hj.2.1, Ne.symm hj.2.2.1, Ne.symm hj.2.2.2]⟩
  obtain ⟨s, hx, hs, hu, -⟩ := exists_unital_frame hv pres e he
    (fun p q hm => (hm (hT _ _)).elim) (fun p q hm => (hm (hT _ _)).elim)
  have hQ : ∀ {a b c d : Fin 5} (p : a ≤ b) (q : b ≤ c) (r : c ≤ d) (j : Fin 5), j ≠ i →
      (∀ s, ![a, b, c, d] s ≠ j) → (ofHom g).Mem (quadMap p q r) := fun _ _ _ j hj hs =>
    (mem_ofHom_horn_iff g _).2 ⟨j, hj, hs⟩
  have sq : ∀ (a b c d : Fin 5) (h : a ≤ b ∧ b ≤ c ∧ c ≤ d) (j : Fin 5), j ≠ i →
      (∀ t, ![a, b, c, d] t ≠ j) → (SimplexFrame.mk e s).Square hx pres h.1 h.2.1 h.2.2 :=
    fun a b c d h j hj ht => (SimplexFrame.mk e s).square_of_pullback_eq hx pres
      (hs _ (hQ h.1 h.2.1 h.2.2 j hj ht)) (i := 0) (j := 1) (l := 2) (m := 3) (by decide)
        (by decide) (by decide)
  have hsq : ∀ {a b c d : Fin 5} (p : a < b) (q : b < c) (r : c < d),
      ¬ (ofHom g).Mem (quadMap p.le q.le r.le) →
        (SimplexFrame.mk e s).Square hx pres p.le q.le r.le := by
    intro a b c d p q r hm
    have hj : ∀ j, j ≠ i → ¬ ∀ t, ![a, b, c, d] t ≠ j := fun j hj ht => hm (hQ _ _ _ j hj ht)
    obtain ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ :
      (a = 1 ∧ b = 2 ∧ c = 3 ∧ d = 4) ∨ (a = 0 ∧ b = 2 ∧ c = 3 ∧ d = 4) ∨
        (a = 0 ∧ b = 1 ∧ c = 3 ∧ d = 4) ∨ (a = 0 ∧ b = 1 ∧ c = 2 ∧ d = 4) ∨
          (a = 0 ∧ b = 1 ∧ c = 2 ∧ d = 3) := by omega
    · obtain rfl : i = 0 := by_contra fun h => hj 0 (Ne.symm h) (by decide)
      exact square_of_squares₀ (sq 0 2 3 4 (by decide) 1 (by decide) (by decide))
        (sq 0 1 3 4 (by decide) 2 (by decide) (by decide))
        (sq 0 1 2 4 (by decide) 3 (by decide) (by decide))
        (sq 0 1 2 3 (by decide) 4 (by decide) (by decide))
    · obtain rfl : i = 1 := by_contra fun h => hj 1 (Ne.symm h) (by decide)
      exact square_of_squares₁ (sq 1 2 3 4 (by decide) 0 (by decide) (by decide))
        (sq 0 1 3 4 (by decide) 2 (by decide) (by decide))
        (sq 0 1 2 4 (by decide) 3 (by decide) (by decide))
        (sq 0 1 2 3 (by decide) 4 (by decide) (by decide))
    · obtain rfl : i = 2 := by_contra fun h => hj 2 (Ne.symm h) (by decide)
      exact square_of_squares₂ (sq 1 2 3 4 (by decide) 0 (by decide) (by decide))
        (sq 0 2 3 4 (by decide) 1 (by decide) (by decide))
        (sq 0 1 2 4 (by decide) 3 (by decide) (by decide))
        (sq 0 1 2 3 (by decide) 4 (by decide) (by decide))
    · obtain rfl : i = 3 := by_contra fun h => hj 3 (Ne.symm h) (by decide)
      exact square_of_squares₃ (sq 1 2 3 4 (by decide) 0 (by decide) (by decide))
        (sq 0 2 3 4 (by decide) 1 (by decide) (by decide))
        (sq 0 1 3 4 (by decide) 2 (by decide) (by decide))
        (sq 0 1 2 3 (by decide) 4 (by decide) (by decide))
    · obtain rfl : i = 4 := by_contra fun h => hj 4 (Ne.symm h) (by decide)
      exact square_of_squares₄ (sq 1 2 3 4 (by decide) 0 (by decide) (by decide))
        (sq 0 2 3 4 (by decide) 1 (by decide) (by decide))
        (sq 0 1 3 4 (by decide) 2 (by decide) (by decide))
        (sq 0 1 2 4 (by decide) 3 (by decide) (by decide))
  obtain ⟨y, hy, hpre⟩ := exists_preExtends_of_square hx hu hs hsq
  have uniq : ∀ a b c d o : Fin 5, a < b → b < c → c < d → d < o →
      a = 0 ∧ b = 1 ∧ c = 2 ∧ d = 3 ∧ o = 4 := by intros; omega
  let z := y.defect 0 1 2 3 4
  let β : Fin 5 → Fin 5 → Fin 5 → Fin 5 → kˣ := fun a b c d =>
    if (a < b ∧ b < c ∧ c < d) ∧ a ≠ i ∧ b ≠ i ∧ c ≠ i ∧ d ≠ i then
      (if i.val % 2 = 0 then z else z⁻¹) else 1
  have hβ : ∀ {a b c d : Fin 5} (p : a ≤ b) (q : b ≤ c) (r : c ≤ d),
      (ofHom g).Mem (quadMap p q r) → β a b c d = 1 := by
    intro a b c d p q r hm
    refine if_neg fun h => ?_
    obtain ⟨j, hj, ht⟩ := (mem_ofHom_horn_iff g _).1 hm
    have h₀ : a ≠ j := ht 0
    have h₁ : b ≠ j := ht 1
    have h₂ : c ≠ j := ht 2
    have h₃ : d ≠ j := ht 3
    omega
  obtain ⟨x, hx', -⟩ := exists_extends_of_defect hv (preExtends_rescale hpre hβ)
    (show (y.rescale β).toSimplexFrame.IsAllowed by
      change y.toSimplexFrame.IsAllowed
      rw [hy]
      exact hx)
    (fun {a b c d o : Fin 5} p q r u _ => by
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := uniq a b c d o p q r u
      rw [y.defect_rescale β p.le q.le r.le u.le]
      fin_cases i <;> simp [β, z])
  exact ⟨x, hx'⟩

theorem exists_extends_horn_of_le (pres : S.GroupPresentation P) {n : ℕ} (hn : 4 ≤ n)
    {i : Fin (n + 2)} (g : (Λ[n + 1, i] : SSet.{max t (w + 1)}) ⟶ S.sSet) :
    ∃ z, (ofHom g).Extends z := by
  have hv := hasVertices_ofHom_horn g (le_trans (by decide) hn)
  have hM : ∀ {m : ℕ}, m < n → ∀ f : Fin (m + 1) →o Fin (n + 2), (ofHom g).Mem f := by
    intro m hm f
    change SSet.stdSimplex.objMk f ∈ (SSet.horn (n + 1) i).obj (op ⦋m⦌)
    rw [SSet.horn_obj_eq_univ i m (by omega)]
    trivial
  obtain ⟨e, he, -⟩ := (ofHom g).exists_edgesExtend fun _ _ _ => pres.obj (𝟙_ P)
  obtain ⟨s, hx, hs, hu, -⟩ := exists_unital_frame hv pres e he
    (fun p q hm => (hm (hM (by omega) _)).elim) (fun p q hm => (hm (hM (by omega) _)).elim)
  obtain ⟨y, hy, hpre⟩ := exists_preExtends_of_square hx hu hs
    fun p q r hm => (hm (hM (by omega) _)).elim
  obtain ⟨x, hx', -⟩ := exists_extends_of_defect hv hpre (hy ▸ hx)
    fun {a b c d o} p q r u hm => by
      by_cases h5 : 5 ≤ n
      · exact (hm (hM (by omega) _)).elim
      obtain rfl : n = 4 := by omega
      have hj : ∀ j : Fin 6, j ≠ i → ∃ t, ![a, b, c, d, o] t = j := fun j hj => by
        by_contra h
        exact hm ((mem_ofHom_horn_iff g _).2 ⟨j, hj, not_exists.1 h⟩)
      have key : ∀ (a b c d o : Fin 6) (_ : a ≤ b ∧ b ≤ c ∧ c ≤ d ∧ d ≤ o) (j : Fin 6), j ≠ i →
          (∀ t, ![a, b, c, d, o] t ≠ j) → y.defect a b c d o = 1 :=
        fun a b c d o h j hj ht => defect_eq_one_of_mem
          (f := quintMap h.1 h.2.1 h.2.2.1 h.2.2.2) (i := 0) (j := 1) (l := 2) (m := 3) (o := 4)
          hpre ((mem_ofHom_horn_iff g _).2 ⟨j, hj, ht⟩) (by decide) (by decide) (by decide)
          (by decide)
      have co := y.defect_cocycle (i₀ := (0 : Fin 6)) (i₁ := 1) (i₂ := 2) (i₃ := 3) (i₄ := 4)
        (i₅ := 5) (by decide) (by decide) (by decide) (by decide) (by decide)
      have six : ∀ a b c d o : Fin 6, a < b → b < c → c < d → d < o →
          (a = 1 ∧ b = 2 ∧ c = 3 ∧ d = 4 ∧ o = 5) ∨
            (a = 0 ∧ b = 2 ∧ c = 3 ∧ d = 4 ∧ o = 5) ∨
            (a = 0 ∧ b = 1 ∧ c = 3 ∧ d = 4 ∧ o = 5) ∨
            (a = 0 ∧ b = 1 ∧ c = 2 ∧ d = 4 ∧ o = 5) ∨
            (a = 0 ∧ b = 1 ∧ c = 2 ∧ d = 3 ∧ o = 5) ∨
            (a = 0 ∧ b = 1 ∧ c = 2 ∧ d = 3 ∧ o = 4) := by
        intros
        omega
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ |
          ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ :=
        six a b c d o p q r u
      · obtain rfl : i = 0 := by_contra fun h => (hj 0 (Ne.symm h)).elim (by decide)
        simpa [
          key 0 2 3 4 5 (by decide) 1 (by decide) (by decide),
          key 0 1 3 4 5 (by decide) 2 (by decide) (by decide),
          key 0 1 2 4 5 (by decide) 3 (by decide) (by decide),
          key 0 1 2 3 5 (by decide) 4 (by decide) (by decide),
          key 0 1 2 3 4 (by decide) 5 (by decide) (by decide)] using co.symm
      · obtain rfl : i = 1 := by_contra fun h => (hj 1 (Ne.symm h)).elim (by decide)
        simpa [
          key 1 2 3 4 5 (by decide) 0 (by decide) (by decide),
          key 0 1 3 4 5 (by decide) 2 (by decide) (by decide),
          key 0 1 2 4 5 (by decide) 3 (by decide) (by decide),
          key 0 1 2 3 5 (by decide) 4 (by decide) (by decide),
          key 0 1 2 3 4 (by decide) 5 (by decide) (by decide)] using co
      · obtain rfl : i = 2 := by_contra fun h => (hj 2 (Ne.symm h)).elim (by decide)
        simpa [
          key 1 2 3 4 5 (by decide) 0 (by decide) (by decide),
          key 0 2 3 4 5 (by decide) 1 (by decide) (by decide),
          key 0 1 2 4 5 (by decide) 3 (by decide) (by decide),
          key 0 1 2 3 5 (by decide) 4 (by decide) (by decide),
          key 0 1 2 3 4 (by decide) 5 (by decide) (by decide)] using co.symm
      · obtain rfl : i = 3 := by_contra fun h => (hj 3 (Ne.symm h)).elim (by decide)
        simpa [
          key 1 2 3 4 5 (by decide) 0 (by decide) (by decide),
          key 0 2 3 4 5 (by decide) 1 (by decide) (by decide),
          key 0 1 3 4 5 (by decide) 2 (by decide) (by decide),
          key 0 1 2 3 5 (by decide) 4 (by decide) (by decide),
          key 0 1 2 3 4 (by decide) 5 (by decide) (by decide)] using co
      · obtain rfl : i = 4 := by_contra fun h => (hj 4 (Ne.symm h)).elim (by decide)
        simpa [
          key 1 2 3 4 5 (by decide) 0 (by decide) (by decide),
          key 0 2 3 4 5 (by decide) 1 (by decide) (by decide),
          key 0 1 3 4 5 (by decide) 2 (by decide) (by decide),
          key 0 1 2 4 5 (by decide) 3 (by decide) (by decide),
          key 0 1 2 3 4 (by decide) 5 (by decide) (by decide)] using co.symm
      · obtain rfl : i = 5 := by_contra fun h => (hj 5 (Ne.symm h)).elim (by decide)
        simpa [
          key 1 2 3 4 5 (by decide) 0 (by decide) (by decide),
          key 0 2 3 4 5 (by decide) 1 (by decide) (by decide),
          key 0 1 3 4 5 (by decide) 2 (by decide) (by decide),
          key 0 1 2 4 5 (by decide) 3 (by decide) (by decide),
          key 0 1 2 3 5 (by decide) 4 (by decide) (by decide)] using co
  exact ⟨x, hx'⟩

/-- **The nerve of a closed presented class is a Kan complex.** -/
theorem kanComplex_sSet (pres : S.GroupPresentation P) : SSet.KanComplex S.sSet := by
  refine SSet.KanComplex.iff.2 fun n i f hf => ?_
  match n, i, f, hf with
  | 0, i, f, _ =>
    obtain ⟨j, hj⟩ := exists_ne i
    refine ⟨SSet.stdSimplex.σ 0 ≫ f j hj, fun j' hj' => ?_⟩
    obtain rfl : j' = j := by omega
    rw [← Category.assoc, SSet.stdSimplex.isTerminalObj₀.hom_ext (_ ≫ _) (𝟙 _), Category.id_comp]
  | n + 1, i, f, hf =>
    have ⟨z, hz⟩ : ∃ z, (ofHom hf.desc).Extends z := by
      match n, i, f, hf with
      | 0, i, f, hf => exact exists_extends_horn₂ pres hf.desc
      | 1, i, f, hf => exact exists_extends_horn₃ pres hf.desc
      | 2, i, f, hf => exact exists_extends_horn₄ pres hf.desc
      | n + 3, i, f, hf => exact exists_extends_horn_of_le pres (by omega) hf.desc
    refine ⟨SSet.yonedaEquiv.symm (z : S.sSet.obj (op ⦋n + 2⦌)), fun j hj => ?_⟩
    have e := ι_comp_symm_eq_of_extends hf.desc hz
    rw [← SSet.horn.IsCompatible.ι_desc hf j hj, ← e, ← Category.assoc, SSet.horn.ι_ι]

end Horn

namespace PartialSimplex

/-- The partial simplex given by a simplex at each vertex. -/
def ofVertices {ι : Type} [Preorder ι] (v : ι → S.Simplex (Fin 1)) : PartialSimplex S ι where
  Mem f := ∀ s, f s = f 0
  mem_comp g hf s := (hf (g s)).trans (hf (g 0)).symm
  simplex f _ := (v (f 0)).pullback S ⟨fun _ => 0, monotone_const⟩
  simplex_comp f hf g := by
    change (v (f (g 0))).pullback S _ = ((v (f 0)).pullback S _).pullback S g
    rw [hf (g 0)]
    rfl

end PartialSimplex

/-- **Any object joins any two vertices of the nerve.** -/
theorem exists_simplex_edge [IsAlgClosed k] [Simple (𝟙_ C.carrier)]
    (pres : S.GroupPresentation P) (x y : S.Simplex (Fin 1)) (M : S.Obj) :
    ∃ z : S.Simplex (Fin 2), z.pullback S ⟨fun _ => 0, monotone_const⟩ = x ∧
      z.pullback S ⟨fun _ => 1, monotone_const⟩ = y ∧ z.edge 0 1 (Fin.zero_le _) = M := by
  let Q := ofVertices (![x, y] : Fin 2 → S.Simplex (Fin 1))
  have hv : Q.HasVertices := fun a s => rfl
  obtain ⟨e, he, hM⟩ := Q.exists_edgesExtend fun _ _ _ => M
  obtain ⟨t, hx, ht, hu, -⟩ := exists_unital_frame hv pres e he
    (fun {a b c : Fin 2} p q _ => absurd (And.intro p q) (by omega))
    (fun {a b c : Fin 2} p q _ => absurd (And.intro p q) (by omega))
  obtain ⟨p, hpf, hp⟩ := exists_preExtends_of_square hx hu ht
    fun {a b c d : Fin 2} p q r _ => by omega
  obtain ⟨z, hz, hze⟩ := exists_extends_of_defect hv hp (hpf ▸ hx)
    fun {a b c d o : Fin 2} p q r s _ => by omega
  refine ⟨z, (hz (n := 0) _ (hv 0)).trans ?_, (hz (n := 0) _ (hv 1)).trans ?_, ?_⟩
  · exact congrArg (fun f => x.pullback S f) (OrderHom.ext _ _ (Subsingleton.elim _ _))
      |>.trans (rfl : x.pullback S OrderHom.id = x)
  · exact congrArg (fun f => y.pullback S f) (OrderHom.ext _ _ (Subsingleton.elim _ _))
      |>.trans (rfl : y.pullback S OrderHom.id = y)
  · have h : z.toFrame.edge 0 1 (Fin.zero_le _) = e 0 1 (Fin.zero_le _) := by rw [hze, hpf]
    exact h.trans (hM 0 1 _ fun h => absurd (h 1) (show (1 : Fin 2) ≠ 0 by decide))

/-- Any two vertices of the nerve are the ends of an edge with any given object. -/
theorem exists_edge_δ_eq [IsAlgClosed k] [Simple (𝟙_ C.carrier)]
    (pres : S.GroupPresentation P) (v w : S.sSet.obj (op ⦋0⦌)) (M : S.Obj) :
    ∃ e : S.sSet.obj (op ⦋1⦌), S.sSet.δ 1 e = v ∧ S.sSet.δ 0 e = w ∧
      (show S.Simplex (Fin 2) from e).edge 0 1 (Fin.zero_le _) = M := by
  obtain ⟨e, h₀, h₁, h⟩ := exists_simplex_edge pres v w M
  refine ⟨e, Eq.trans ?_ h₀, Eq.trans ?_ h₁, h⟩
  · exact congrArg (fun f => e.pullback S f)
      (OrderHom.ext _ _ (funext fun a => by fin_cases a; rfl))
  · exact congrArg (fun f => e.pullback S f)
      (OrderHom.ext _ _ (funext fun a => by fin_cases a; rfl))

/-- Any two vertices of the nerve are the ends of an edge. -/
theorem exists_δ_eq [IsAlgClosed k] [Simple (𝟙_ C.carrier)]
    (pres : S.GroupPresentation P) (v w : S.sSet.obj (op ⦋0⦌)) :
    ∃ e : S.sSet.obj (op ⦋1⦌), S.sSet.δ 1 e = v ∧ S.sSet.δ 0 e = w :=
  (exists_edge_δ_eq pres v w S.unit).imp fun _ h => ⟨h.1, h.2.1⟩

end TensorCat.BimodClass

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w

variable {k : Type w} [Field k]

/-- **The nerve of the Brauer–Picard 2-group is a Kan complex.** -/
theorem kanComplex_brauerPicardSSet [IsAlgClosed k] (C : FinTensorCat.{w, w, w + 1} k)
    [Simple (𝟙_ C.carrier)] : SSet.KanComplex (brauerPicardSSet C) :=
  BimodClass.kanComplex_sSet (brauerPicardPresentation C)

end TensorCat
