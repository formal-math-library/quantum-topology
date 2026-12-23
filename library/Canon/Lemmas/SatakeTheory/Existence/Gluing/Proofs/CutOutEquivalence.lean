import Canon.Lemmas.FurtherTheory.InfinityCat.StableReflection
import Canon.Lemmas.SatakeTheory.Existence.Gluing.LocalObjects
import Canon.Lemmas.SatakeTheory.Existence.Strata.Proofs.LabelLoci
import Canon.Lemmas.Triangulated.AdamsResolution

/-!
# Equivalences of sheaves glued along cut-out loci

Let finitely many loci `S p` and complementary loci `O p` be cut out in `V`, with the parts over
the `O p` affine, and let `q` be a map of prestacks over `V_dR`.  A sheaf is an extension of sheaves
that are supported on `S p` or extended from the part over `O p`, for all `p`.  So pullback along
`q` is an equivalence as soon as it is essentially surjective on the parts where the loci are
decided, and bijective on morphisms into sheaves supported on some of the `S p`, over the part on
the other `O p`.

## Main definitions and results

* `SatakeTheory.restrictOver`, `SatakeTheory.LiesOver`: parts over a set of points.
* `SatakeTheory.bijective_map_open`: morphisms into sheaves extended from the complementary locus.
* `SatakeTheory.isEquivalence_of_forall_cutOut`: the criterion.
-/

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Simplicial Opposite
  DerivedGeometry InfinityCat InfinityFoundations SSet

noncomputable section

namespace SatakeTheory

open DerivedGeometry.Prestack DerivedGeometry.ClassicalPrestack LanglandsTheory.Kashiwara
open Tori (AcyclicOver)

variable {k : Type u} [Field k] [CharZero k] {V : ClassicalPrestack k}

section

variable {S O L : Set V.obj} {P Q : Prestack k} {t : Q ⟶ deRham V}

/-- All points of a prestack lie over a set of points. -/
def LiesOver {Q : Prestack k} (t : Q ⟶ deRham V) (L : Set V.obj) : Prop :=
  ∀ y, (Hom.points t).app (op ⦋0⦌) y ∈ deRhamSet V L

omit [CharZero k] in
/-- Maps to a prestack over a set of points. -/
theorem LiesOver.comp (h : LiesOver t L) (q : P ⟶ Q) : LiesOver (q ≫ t) L := fun y =>
  h ((Hom.points q).app _ y)

omit [CharZero k] in
/-- The part over a set of points lies over it. -/
theorem liesOver_subprestack
    (hL : ∀ a b, SSet.Edge a b → a ∈ deRhamSet V L → b ∈ deRhamSet V L) :
    LiesOver (subprestackMap Q (subprestack.preimage_closed hL t) ≫ t) L := fun y =>
  (vertex_mem_fullSubcomplex_iff y.1).1 y.2

variable (t) in
/-- Restriction of sheaves to the part over a set of points. -/
abbrev restrictOver (hL : ∀ a b, SSet.Edge a b → a ∈ deRhamSet V L → b ∈ deRhamSet V L) :
    qcohHo.obj (op Q) ⥤ qcohHo.obj (op (subprestack Q (subprestack.preimage_closed hL t))) :=
  sheafPullback (subprestackMap Q (subprestack.preimage_closed hL t))

/-- A sheaf restricts to zero when it has no homology over the set. -/
theorem isZero_restrictOver_iff
    (hL : ∀ a b, SSet.Edge a b → a ∈ deRhamSet V L → b ∈ deRhamSet V L)
    (N : qcohHo.obj (op Q)) : IsZero ((restrictOver t hL).obj N) ↔ AcyclicOver t L N :=
  isZero_restrict_iff _ N

/-- Pullbacks of sheaves without homology over a set of points have none over it. -/
theorem acyclicOver_pullback {N : qcohHo.obj (op Q)}
    (hN : AcyclicOver t O N) (q : P ⟶ Q) : AcyclicOver (q ≫ t) O ((sheafPullback q).obj N) :=
  fun _ hy n => (valueTuple_pullback q N.as.as _).symm ▸ hN _ hy n

/-- A sheaf without homology over both loci of a pair is zero. -/
theorem isZero_of_acyclicOver (h : CutOut V S O) {N : qcohHo.obj (op Q)} (hS : AcyclicOver t S N)
    (hO : AcyclicOver t O N) : IsZero N :=
  (Tori.isZero_iff_forall_homologyVanishes N).2 fun _ =>
    h.homologyVanishes_of_subset t N.as.as (Q := Set.univ) (fun _ _ _ _ => trivial)
      (fun z _ hz => hS z hz) (fun z _ hz => hO z hz) trivial

end

variable [iH : ∀ T : Prestack k, HasShift (qcohHo.obj (op T)) ℤ]
  [iP : ∀ T : Prestack k, Preadditive (qcohHo.obj (op T))]
  [iZ : ∀ T : Prestack k, HasZeroObject (qcohHo.obj (op T))]
  [iA : ∀ (T : Prestack k) (n : ℤ), (shiftFunctor (qcohHo.obj (op T)) n).Additive]
  [iT : ∀ T : Prestack k, Pretriangulated (qcohHo.obj (op T))]
  [iC : ∀ {S T : Prestack k} (φ : S ⟶ T), (sheafPullback φ).CommShift ℤ]
  [iE : ∀ {S T : Prestack k} (φ : S ⟶ T), (sheafPullback φ).IsTriangulated]

section

variable {S O L : Set V.obj} {P Q : Prestack k} {t : Q ⟶ deRham V}

omit iZ iT iE in
/-- Shifts of a sheaf without homology over a locus have none over it. -/
theorem acyclicOver_shift (hL : ∀ a b, SSet.Edge a b → a ∈ deRhamSet V L → b ∈ deRhamSet V L)
    {N : qcohHo.obj (op Q)} (hN : AcyclicOver t L N) (n : ℤ) : AcyclicOver t L (N⟦n⟧) :=
  (isZero_restrictOver_iff hL _).1
    (isZero_obj_shift (restrictOver t hL) ((isZero_restrictOver_iff hL N).2 hN) n)

variable (h : CutOut V S O)
  (haff : IsAffineMorphism (dgPointsMap (subprestackMap Q
    (subprestack.preimage_closed h.deRhamSet_open_closed t))))

omit iH iZ iA iT iC iE in
include haff in
/-- Restriction to the complementary locus has a fully faithful right adjoint, with values without
homology over the locus. -/
theorem exists_rightAdjoint_open :
    ∃ (R : _ ⥤ qcohHo.obj (op Q)) (_ : restrictOver t h.deRhamSet_open_closed ⊣ R), R.Full ∧
      R.Faithful ∧ ∀ M, AcyclicOver t S (R.obj M) := by
  obtain ⟨G, -, adj, hf, hf'⟩ := exists_pushforward_subprestackMap _ haff
  obtain ⟨L, adj', -, hL⟩ := exists_leftAdjoint_restrictTo h t
  exact ⟨_, adj, hf, hf', fun M => (isZero_restrictOver_iff h.deRhamSet_closed _).1
    (isZero_obj_right adj adj' (fun X =>
      (isZero_restrictOver_iff h.deRhamSet_open_closed _).2 (hL X)) M)⟩

include haff in
/-- **Morphisms into a sheaf without homology over a locus** are their restrictions to the
complementary one. -/
theorem bijective_map_open {N : qcohHo.obj (op Q)} (hN : AcyclicOver t S N)
    (F : qcohHo.obj (op Q)) :
    Function.Bijective fun f : F ⟶ N => (restrictOver t h.deRhamSet_open_closed).map f := by
  obtain ⟨R, adj, hf, hf', hR⟩ := exists_rightAdjoint_open h haff
  have hS := isZero_restrictOver_iff (Q := Q) (t := t) h.deRhamSet_closed
  have hO := isZero_restrictOver_iff (Q := Q) (t := t) h.deRhamSet_open_closed
  have := isIso_unit_app_of_isZero (i := restrictOver t h.deRhamSet_closed) adj
    (fun M => (hS _).2 (hR M))
    (fun K h₁ h₂ => isZero_of_acyclicOver h ((hS K).1 h₁) ((hO K).1 h₂)) ((hS N).2 hN)
  exact FurtherTheory.bijective_map_of_isIso_unit adj F N

include h in
omit iC iE in
/-- **The triangle of a cut-out locus**, of sheaves without homology wherever the given one has
none. -/
theorem exists_triangle_acyclicOver
    (hψ : ∀ T : Prestack k,
      letI : HasShift (hoFunctor.obj (QCoh T : SSet.{u + 1})) ℤ := iH T
      ∃ ψ : SuspensionIso (QCoh T : SSet.{u + 1})
        (shiftFunctor (hoFunctor.obj (QCoh T : SSet.{u + 1})) (1 : ℤ)),
        ∀ K : Triangle (qcohHo.obj (op T)),
          K ∈ (distTriang (qcohHo.obj (op T))) ↔ IsCofiberTriangle ψ K)
    (M : qcohHo.obj (op Q)) :
    ∃ (N C : qcohHo.obj (op Q)) (f : N ⟶ M) (g : M ⟶ C) (d : C ⟶ N⟦(1 : ℤ)⟧),
      Triangle.mk f g d ∈ distTriang (qcohHo.obj (op Q)) ∧ AcyclicOver t O N ∧
      AcyclicOver t S C ∧ ∀ L : Set V.obj,
        (∀ a b, SSet.Edge a b → a ∈ deRhamSet V L → b ∈ deRhamSet V L) → AcyclicOver t L M →
          AcyclicOver t L N ∧ AcyclicOver t L C := by
  let _ : HasShift (hoFunctor.obj (QCoh Q : SSet.{u + 1})) ℤ := iH Q
  let _ : Preadditive (hoFunctor.obj (QCoh Q : SSet.{u + 1})) := iP Q
  have : HasZeroObject (hoFunctor.obj (QCoh Q : SSet.{u + 1})) := iZ Q
  have : ∀ n : ℤ, (shiftFunctor (hoFunctor.obj (QCoh Q : SSet.{u + 1})) n).Additive := iA Q
  let _ : Pretriangulated (hoFunctor.obj (QCoh Q : SSet.{u + 1})) := iT Q
  obtain ⟨ψ, hdist⟩ := hψ Q
  obtain ⟨T, hT, rfl, hN, hC, hN', hC'⟩ := h.exists_triangle t ψ hdist M
  refine ⟨T.obj₁, T.obj₃, T.mor₁, T.mor₂, T.mor₃, hT, hN, hC, fun L hL hM =>
    ⟨fun y hy n => ?_, fun y hy n => ?_⟩⟩
  · exact h.homologyVanishes_of_subset t T.obj₁.as.as (fun a b g => hL _ _ (g.map (Hom.points t)))
      (fun z hz hzS m => (hN' z hzS m).2 (hM z hz m)) (fun z _ hzO => hN z hzO) hy n
  · exact h.homologyVanishes_of_subset t T.obj₃.as.as (fun a b g => hL _ _ (g.map (Hom.points t)))
      (fun z _ hzS => hC z hzS) (fun z hz hzO m => (hC' z hzO m).2 (hM z hz m)) hy n

end

section

variable {κ : Type*} {S O : κ → Set V.obj} (h : ∀ p, CutOut V (S p) (O p))
  (haff : ∀ (p : κ) {U : Prestack k} (t : U ⟶ deRham V), IsAffineMorphism (dgPointsMap
    (subprestackMap U (subprestack.preimage_closed (h p).deRhamSet_open_closed t))))
  (hψ : ∀ T : Prestack k,
    letI : HasShift (hoFunctor.obj (QCoh T : SSet.{u + 1})) ℤ := iH T
    ∃ ψ : SuspensionIso (QCoh T : SSet.{u + 1})
      (shiftFunctor (hoFunctor.obj (QCoh T : SSet.{u + 1})) (1 : ℤ)),
      ∀ K : Triangle (qcohHo.obj (op T)),
        K ∈ (distTriang (qcohHo.obj (op T))) ↔ IsCofiberTriangle ψ K)
  {T : ∀ {P Q : Prestack k}, (P ⟶ Q) → (Q ⟶ deRham V) → Prop}
  (hT : ∀ {P Q : Prestack k} {q : P ⟶ Q} {t : Q ⟶ deRham V}, T q t → ∀ {L : Set V.obj}
    (hL : ∀ a b, SSet.Edge a b → a ∈ deRhamSet V L → b ∈ deRhamSet V L),
      T (subprestack.change hL t q) (subprestackMap _ (subprestack.preimage_closed hL t) ≫ t))
  (htate : ∀ {P Q : Prestack k} {q : P ⟶ Q} {t : Q ⟶ deRham V}, T q t →
    ∀ N : qcohHo.obj (op Q), (∀ p, LiesOver t (O p) ∨ AcyclicOver t (O p) N) →
      ∀ F, Function.Bijective fun f : F ⟶ N => (sheafPullback q).map f)

include haff hψ hT htate in
/-- **Full faithfulness, by dévissage** of the sheaf in the target. -/
theorem bijective_map_of_forall_cutOut (s : Finset κ) {P Q : Prestack k} {q : P ⟶ Q}
    {t : Q ⟶ deRham V} (hq : T q t) (N : qcohHo.obj (op Q))
    (hN : ∀ p ∉ s, LiesOver t (O p) ∨ AcyclicOver t (O p) N)
    (F : qcohHo.obj (op Q)) : Function.Bijective fun f : F ⟶ N => (sheafPullback q).map f := by
  classical
  induction s using Finset.induction generalizing P Q with
  | empty => exact htate hq N (fun p => hN p (Finset.notMem_empty p)) F
  | insert p s hp ih =>
    have h₁ : ∀ M : qcohHo.obj (op Q), AcyclicOver t (O p) M →
        (∀ p' ∉ insert p s, LiesOver t (O p') ∨ AcyclicOver t (O p') M) →
          Function.Bijective fun f : F ⟶ M => (sheafPullback q).map f := fun M hM hM' =>
      ih hq M (fun p' hp' => by
        by_cases e : p' = p
        · exact .inr (e ▸ hM)
        · exact hM' p' (by simp [e, hp'])) F
    have h₃ : ∀ M : qcohHo.obj (op Q), AcyclicOver t (S p) M →
        (∀ p' ∉ insert p s, LiesOver t (O p') ∨ AcyclicOver t (O p') M) →
          Function.Bijective fun f : F ⟶ M => (sheafPullback q).map f := fun M hM hM' => by
      have hO := (h p).deRhamSet_open_closed
      refine bijective_map_of_functors (j := restrictOver t hO) (j' := restrictOver (q ≫ t) hO)
        (G' := sheafPullback (subprestack.change hO t q))
        (eqToIso (sheafPullback_square (subprestack.change_ι hO t q).symm))
        (bijective_map_open (h p) (haff p t) hM F)
        (bijective_map_open (h p) (haff p (q ≫ t)) (acyclicOver_pullback hM q) _)
        (ih (hT hq hO) _ (fun p' hp' => ?_) _)
      by_cases e : p' = p
      · rw [e]
        exact .inl (liesOver_subprestack hO)
      · exact (hM' p' (by simp [e, hp'])).imp (fun h' => h'.comp _) fun h' =>
          acyclicOver_pullback h' (subprestackMap Q (subprestack.preimage_closed hO t))
    obtain ⟨N₁, N₃, f, g, d, hd, hN₁, hN₃, hL⟩ := exists_triangle_acyclicOver (t := t) (h p) hψ N
    have hN₁' : ∀ p' ∉ insert p s, LiesOver t (O p') ∨ AcyclicOver t (O p') N₁ := fun p' hp' =>
      (hN p' hp').imp_right fun h' => (hL _ (h p').deRhamSet_open_closed h').1
    have hN₃' : ∀ p' ∉ insert p s, LiesOver t (O p') ∨ AcyclicOver t (O p') N₃ := fun p' hp' =>
      (hN p' hp').imp_right fun h' => (hL _ (h p').deRhamSet_open_closed h').2
    exact (sheafPullback q).bijective_map_of_triangle F _ hd (h₁ N₁ hN₁ hN₁') (h₃ N₃ hN₃ hN₃')
      (h₁ _ (acyclicOver_shift (h p).deRhamSet_open_closed hN₁ 1) fun p' hp' =>
        (hN₁' p' hp').imp_right fun h' => acyclicOver_shift (h p').deRhamSet_open_closed h' 1).1
      (h₃ _ (acyclicOver_shift (h p).deRhamSet_closed hN₃ (-1)) fun p' hp' =>
        (hN₃' p' hp').imp_right fun h' => acyclicOver_shift (h p').deRhamSet_open_closed h' _).2

variable [Finite κ] (hdec : ∀ {P Q : Prestack k} {q : P ⟶ Q} {t : Q ⟶ deRham V}, T q t →
    (∀ p, LiesOver t (S p) ∨ LiesOver t (O p)) → (sheafPullback q).EssSurj)

include haff hψ hT htate hdec in
/-- **Essential surjectivity, by dévissage.** -/
theorem essSurj_of_forall_cutOut (s : Finset κ) {P Q : Prestack k} {q : P ⟶ Q}
    {t : Q ⟶ deRham V} (hq : T q t) (hs : ∀ p ∉ s, LiesOver t (S p) ∨ LiesOver t (O p)) :
    (sheafPullback q).EssSurj := by
  classical
  have := Fintype.ofFinite κ
  induction s using Finset.induction generalizing P Q with
  | empty => exact hdec hq fun p => hs p (Finset.notMem_empty p)
  | insert p s hp ih =>
    have hff := fun N F => bijective_map_of_forall_cutOut h haff hψ hT htate Finset.univ hq N
      (fun p hp => absurd (Finset.mem_univ p) hp) F
    have : (sheafPullback q).Full := ⟨fun {F N} => (hff N F).2⟩
    have hS := (h p).deRhamSet_closed
    have hO := (h p).deRhamSet_open_closed
    have h₁ : (sheafPullback (subprestack.change hS t q)).EssSurj :=
      ih (hT hq hS) fun p' hp' => by
        by_cases e : p' = p
        · rw [e]
          exact .inl (liesOver_subprestack hS)
        · exact (hs p' (by simp [e, hp'])).imp (fun h' => h'.comp _) fun h' => h'.comp _
    have h₃ : (sheafPullback (subprestack.change hO t q)).EssSurj :=
      ih (hT hq hO) fun p' hp' => by
        by_cases e : p' = p
        · rw [e]
          exact .inr (liesOver_subprestack hO)
        · exact (hs p' (by simp [e, hp'])).imp (fun h' => h'.comp _) fun h' => h'.comp _
    refine ⟨fun E => ?_⟩
    obtain ⟨N₁, N₃, f, g, d, hd, hN₁, hN₃, -⟩ :=
      exists_triangle_acyclicOver (t := q ≫ t) (h p) hψ E
    have hE₁ : (sheafPullback q).essImage N₁ := by
      obtain ⟨L, adj, hu, hL⟩ := exists_leftAdjoint_restrictTo (h p) t
      refine essImage_of_square (j := restrictOver t hS) (j' := restrictOver (q ≫ t) hS)
        (eqToIso (sheafPullback_square (subprestack.change_ι hS t q).symm)) fun M =>
          ⟨L.obj M, ⟨(@asIso _ _ _ _ (adj.unit.app M) inferInstance).symm⟩, fun A hA A' _ => ?_⟩
      have hA' : AcyclicOver (q ≫ t) (O p) A := by
        rcases hA with rfl | rfl
        exacts [acyclicOver_pullback (hL M) q, hN₁]
      exact hA'.bijective_map (h p) A'
    have hE₃ : (sheafPullback q).essImage N₃ := by
      obtain ⟨R, adj, hf, hf', hR⟩ := exists_rightAdjoint_open (h p) (haff p t)
      refine essImage_of_square (j := restrictOver t hO) (j' := restrictOver (q ≫ t) hO)
        (eqToIso (sheafPullback_square (subprestack.change_ι hO t q).symm)) fun M =>
          ⟨R.obj M, ⟨@asIso _ _ _ _ (adj.counit.app M) inferInstance⟩, fun A _ A' hA' => ?_⟩
      have hA : AcyclicOver (q ≫ t) (S p) A' := by
        rcases hA' with rfl | rfl
        exacts [acyclicOver_pullback (hR M) q, hN₃]
      exact bijective_map_open (h p) (haff p (q ≫ t)) hA A
    exact (sheafPullback q).essImage.ext_of_isTriangulatedClosed₂ _ hd hE₁ hE₃

omit iH iP iZ iA iT iC iE hψ in
include haff hT htate hdec in
/-- **Pullback of sheaves is an equivalence** when it is essentially surjective where all loci are
decided, and bijective on morphisms into sheaves without homology over the complementary loci. -/
theorem isEquivalence_of_forall_cutOut {P Q : Prestack k} {q : P ⟶ Q} {t : Q ⟶ deRham V}
    (hq : T q t) : (sheafPullback q).IsEquivalence := by
  have := Fintype.ofFinite κ
  obtain ⟨_, _, _, _, _, _, -, _, -, -, hψ⟩ := exists_triangulated_qcohHo (k := k)
  have hff := fun N F => bijective_map_of_forall_cutOut h haff hψ hT htate Finset.univ hq N
    (fun p hp => absurd (Finset.mem_univ p) hp) F
  have := essSurj_of_forall_cutOut h haff hψ hT htate hdec Finset.univ hq
    fun p hp => absurd (Finset.mem_univ p) hp
  exact { full := ⟨fun {F N} => (hff N F).2⟩, faithful := ⟨fun {F N} => @(hff N F).1⟩ }

end

end SatakeTheory

end
