import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.ChordIdem
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.PetalCount
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.InadmissibleVertex
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.LoopValue

/-!
# An upper bound from vectors on rows of petals

A space spanned by vectors for the morphisms into rows of petals, in which negligible morphisms
give zero and a row of diagrams with a turn inside a bundle gives vectors of rows with fewer
strands, has at most the dimension of the sum of the vacuum multiplicities of the colourings up to
the level: modulo shorter rows every row may be put behind idempotents with coefficient one at
straight strands, and those on more strands than the level are negligible.

## Main results

* `Canon.TL.finrank_le_sum_petalMultiplicity`
-/

noncomputable section

universe u

namespace Canon.TL

open CategoryTheory CategoryTheory.Idempotents Module Polynomial
open PlanarMatching (petalSize petalMatching)

variable {K : Type u} [Field K] {δ : K} {k g : ℕ}

/-- A row of petals with given endomorphisms on the bundles, the same on the two of one petal. -/
def petalTensor : ∀ {g : ℕ} {a : Fin g → ℕ}, (∀ j, TemperleyLieb δ (a j)) →
    (TLCat.of δ (petalSize a) ⟶ TLCat.of δ (petalSize a))
  | 0, _, _ => 𝟙 (TLCat.of δ 0)
  | g + 1, _, J => tensorHom δ (tensorHom δ (petalTensor fun j => J j.castSucc)
      (J (Fin.last g)).asHom) (J (Fin.last g)).asHom

/-- With the Jones–Wenzl idempotents it is the idempotent of the row. -/
theorem petalTensor_jonesWenzl : ∀ {g : ℕ} (a : Fin g → ℕ),
    petalTensor (fun j => jonesWenzl δ (a j)) = petalIdem δ a
  | 0, _ => rfl
  | g + 1, a => by
    show tensorHom δ (tensorHom δ (petalTensor fun j => jonesWenzl δ (a j.castSucc)) _) _ = _
    rw [petalTensor_jonesWenzl fun j => a j.castSucc]
    rfl

/-- A row with a negligible bundle is negligible. -/
theorem isNegligible_petalTensor : ∀ {g : ℕ} {a : Fin g → ℕ} {J : ∀ j, TemperleyLieb δ (a j)}
    (j : Fin g), IsNegligible (J j).asHom → IsNegligible (petalTensor J)
  | 0, _, _, j, _ => j.elim0
  | g + 1, a, J, j, h => by
    induction j using Fin.lastCases with
    | last => exact isTensorIdeal_negligible.tensor_left _ h
    | cast j =>
      exact isTensorIdeal_negligible.tensor_right _
        (isTensorIdeal_negligible.tensor_right _ (isNegligible_petalTensor j h))

/-- The span of the rows of diagrams with a bundle that is not straight strands. -/
def petalTurnSpan (δ : K) (a : Fin g → ℕ) :
    Submodule K (TLCat.of δ (petalSize a) ⟶ TLCat.of δ (petalSize a)) :=
  Submodule.span K {f | ∃ X : ∀ j, PlanarMatching (a j) (a j) × PlanarMatching (a j) (a j),
    (∃ j, (X j).1 ≠ PlanarMatching.id (a j) ∨ (X j).2 ≠ PlanarMatching.id (a j)) ∧
      f = diagram δ (petalMatching X)}

/-- Juxtapositions of members of spans lie in a submodule that has all those of the generators. -/
theorem tensorHom_mem_of_mem_span {n m n' m' : ℕ}
    {s : Set (TLCat.of δ n ⟶ TLCat.of δ m)} {t : Set (TLCat.of δ n' ⟶ TLCat.of δ m')}
    {S : Submodule K (TLCat.of δ (n + n') ⟶ TLCat.of δ (m + m'))}
    (h : ∀ f ∈ s, ∀ f' ∈ t, tensorHom δ f f' ∈ S) {f} (hf : f ∈ Submodule.span K s) {f'}
    (hf' : f' ∈ Submodule.span K t) : tensorHom δ f f' ∈ S := by
  induction hf, hf' using Submodule.span_induction₂ with
  | mem_mem x y hx hy => exact h x hx y hy
  | zero_left y _ => rw [zero_tensorHom]; exact S.zero_mem
  | zero_right x _ => rw [tensorHom_zero]; exact S.zero_mem
  | add_left x y z _ _ _ hx hy => rw [add_tensorHom]; exact S.add_mem hx hy
  | add_right x y z _ _ _ hx hy => rw [tensorHom_add]; exact S.add_mem hx hy
  | smul_left r x y _ _ hx => rw [smul_tensorHom]; exact S.smul_mem r hx
  | smul_right r x y _ _ hx => rw [tensorHom_smul]; exact S.smul_mem r hx

/-- A juxtaposition `P ⊗ Y ⊗ Y` differs from the identity by members of a submodule that holds
the juxtapositions of generators of which one comes from the difference of its factor from the
identity. -/
theorem tensorHom_sub_id_mem {n m : ℕ} {P : TLCat.of δ n ⟶ TLCat.of δ n}
    {Y : TLCat.of δ m ⟶ TLCat.of δ m} {s s₀ : Set (TLCat.of δ n ⟶ TLCat.of δ n)}
    {t t₀ : Set (TLCat.of δ m ⟶ TLCat.of δ m)}
    {W : Submodule K (TLCat.of δ (n + m + m) ⟶ TLCat.of δ (n + m + m))}
    (hP : P - 𝟙 (TLCat.of δ n) ∈ Submodule.span K s)
    (hY : Y - 𝟙 (TLCat.of δ m) ∈ Submodule.span K t)
    (hn : 𝟙 (TLCat.of δ n) ∈ Submodule.span K s₀) (hm : ∀ y, y ∈ Submodule.span K t₀)
    (h1 : ∀ f ∈ s, ∀ d ∈ t₀, ∀ e ∈ t₀, tensorHom δ (tensorHom δ f d) e ∈ W)
    (h2 : ∀ f ∈ s₀, ∀ d ∈ t, ∀ e ∈ t₀, tensorHom δ (tensorHom δ f d) e ∈ W)
    (h3 : ∀ f ∈ s₀, ∀ d ∈ t₀, ∀ e ∈ t, tensorHom δ (tensorHom δ f d) e ∈ W) :
    tensorHom δ (tensorHom δ P Y) Y - 𝟙 (TLCat.of δ (n + m + m)) ∈ W := by
  have key : ∀ {s : Set (TLCat.of δ n ⟶ TLCat.of δ n)} {t u : Set (TLCat.of δ m ⟶ TLCat.of δ m)}
      {f d e}, (∀ f ∈ s, ∀ d ∈ t, ∀ e ∈ u, tensorHom δ (tensorHom δ f d) e ∈ W) →
      f ∈ Submodule.span K s → d ∈ Submodule.span K t → e ∈ Submodule.span K u →
      tensorHom δ (tensorHom δ f d) e ∈ W := by
    intro s t u f d e h hf hd he
    refine tensorHom_mem_of_mem_span (s := Set.image2 (tensorHom δ) s t) ?_
      (tensorHom_mem_of_mem_span
        (fun f hf d hd => Submodule.subset_span (Set.mem_image2_of_mem hf hd)) hf hd) he
    rintro _ ⟨f, hf, d, hd, rfl⟩ e he
    exact h f hf d hd e he
  refine Set.mem_of_eq_of_mem ?_ (W.add_mem (W.add_mem (key h1 hP (hm Y) (hm Y))
    (key h2 hn hY (hm Y))) (key h3 hn (hm (𝟙 _)) hY))
  simp only [sub_tensorHom, tensorHom_sub, tensorHom_id_id]
  abel

/-- The diagrams span the morphisms. -/
theorem mem_span_range_diagram {n m : ℕ} (y : TLCat.of δ n ⟶ TLCat.of δ m) :
    y ∈ Submodule.span K (Set.range (diagram δ (n := n) (m := m))) := by
  rw [← (basis δ n m).sum_repr y]
  refine Submodule.sum_mem _ fun D _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  exact ⟨D, (basis_apply δ D).symm⟩

/-- A juxtaposition of diagrams in which a bundle is not straight is a turn of the row. -/
theorem tensorHom_diagram_mem_petalTurnSpan {g : ℕ} {a : Fin (g + 1) → ℕ}
    {X : ∀ j : Fin g, PlanarMatching (a j.castSucc) (a j.castSucc) ×
      PlanarMatching (a j.castSucc) (a j.castSucc)}
    {D E : PlanarMatching (a (Fin.last g)) (a (Fin.last g))}
    (h : (∃ j, (X j).1 ≠ PlanarMatching.id _ ∨ (X j).2 ≠ PlanarMatching.id _) ∨
      D ≠ PlanarMatching.id _ ∨ E ≠ PlanarMatching.id _) :
    tensorHom δ (tensorHom δ (diagram δ (petalMatching X)) (diagram δ D)) (diagram δ E) ∈
      petalTurnSpan δ a := by
  refine Submodule.subset_span ⟨Fin.lastCases (D, E) X, ?_, ?_⟩
  · rcases h with ⟨j, hj⟩ | hj
    · exact ⟨j.castSucc, by simpa using hj⟩
    · exact ⟨Fin.last g, by simpa using hj⟩
  · rw [tensorHom_diagram, tensorHom_diagram]
    simp only [petalMatching, Fin.lastCases_castSucc, Fin.lastCases_last]
    rfl

/-- A row with coefficient one in every bundle differs from straight strands by rows with a turn. -/
theorem petalTensor_sub_id_mem : ∀ {g : ℕ} {a : Fin g → ℕ} {J : ∀ j, TemperleyLieb δ (a j)},
    (∀ j, idCoeff (J j) = 1) → petalTensor J - 𝟙 (TLCat.of δ (petalSize a)) ∈ petalTurnSpan δ a
  | 0, a, J, _ => by
    rw [show petalTensor J - 𝟙 (TLCat.of δ (petalSize a)) = 0 from sub_self _]
    exact Submodule.zero_mem _
  | g + 1, a, J, hJ => by
    refine tensorHom_sub_id_mem (petalTensor_sub_id_mem fun j => hJ j.castSucc)
      (by simpa [hJ (Fin.last g)] using sub_idCoeff_smul_mem (J (Fin.last g)))
      (s₀ := Set.range fun X : ∀ j : Fin g, PlanarMatching (a j.castSucc) (a j.castSucc) ×
        PlanarMatching (a j.castSucc) (a j.castSucc) => diagram δ (petalMatching X))
      (Submodule.subset_span ⟨_, diagram_petalMatching_id fun j => a j.castSucc⟩)
      mem_span_range_diagram ?_ ?_ ?_
    · rintro _ ⟨X, hX, rfl⟩ _ ⟨D, rfl⟩ _ ⟨E, rfl⟩
      exact tensorHom_diagram_mem_petalTurnSpan (.inl hX)
    · rintro _ ⟨X, rfl⟩ _ ⟨D, hD, rfl⟩ _ ⟨E, rfl⟩
      exact tensorHom_diagram_mem_petalTurnSpan (.inr (.inl hD))
    · rintro _ ⟨X, rfl⟩ _ ⟨D, rfl⟩ _ ⟨E, hE, rfl⟩
      exact tensorHom_diagram_mem_petalTurnSpan (.inr (.inr hE))

variable {V : Type*} [AddCommGroup V] [Module K V]
  (v : ∀ a : Fin g → ℕ, (TLCat.of δ 0 ⟶ TLCat.of δ (petalSize a)) →ₗ[K] V)

/-- The vectors of rows with fewer strands in all. -/
def shorterRows (a : Fin g → ℕ) : Submodule K V :=
  ⨆ (b : Fin g → ℕ) (_ : ∑ j, b j < ∑ j, a j), LinearMap.range (v b)

section Bound

variable (hu : ∀ j : ℕ, 1 ≤ j → j < k + 1 → (Chebyshev.S K j).eval δ ≠ 0)
  (h0 : (Chebyshev.S K (k + 1 : ℕ)).eval δ = 0)
  (hneg : ∀ a x (z : TLCat.of δ (petalSize a) ⟶ TLCat.of δ (petalSize a)),
    IsNegligible z → v a (x ≫ z) = 0)
  (hturn : ∀ a (x : TLCat.of δ 0 ⟶ TLCat.of δ (petalSize a))
    (X : ∀ j, PlanarMatching (a j) (a j) × PlanarMatching (a j) (a j)),
    (∃ j, (X j).1 ≠ PlanarMatching.id (a j) ∨ (X j).2 ≠ PlanarMatching.id (a j)) →
      v a (x ≫ diagram δ (petalMatching X)) ∈ shorterRows v a)

include hu h0 in
/-- Every number of strands has an element with coefficient one at straight strands that is the
idempotent up to the level and negligible above it. -/
theorem exists_clasp (n : ℕ) : ∃ J : TemperleyLieb δ n, idCoeff J = 1 ∧
    (n ≤ k → J = jonesWenzl δ n) ∧ (k < n → IsNegligible J.asHom) := by
  rcases le_or_gt n k with hn | hn
  · exact ⟨jonesWenzl δ n,
      (isJonesWenzl_jonesWenzl_of_le hu (by omega : n ≤ k + 1)).isInternalClasp.idCoeff_eq_one,
      fun _ => rfl, fun h => absurd h (not_lt.2 hn)⟩
  · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (show k + 1 ≤ n from hn)
    refine ⟨End.of (tensorHom δ (jonesWenzl δ (k + 1)).asHom (𝟙 (TLCat.of δ r))), ?_,
      fun h => absurd h (by omega), fun _ => (isNegligible_jonesWenzl hu h0).tensorHom_id r⟩
    rw [idCoeff_tensorHom, ← diagram_id, idCoeff_diagram, if_pos rfl, mul_one]
    exact (isJonesWenzl_jonesWenzl_of_le hu le_rfl).isInternalClasp.idCoeff_eq_one

/-- The vectors behind the idempotents of the colourings up to the level. -/
def colouredRows (k : ℕ) : Submodule K V :=
  ⨆ a : Fin g → Fin (k + 1),
    LinearMap.range ((v fun j => (a j : ℕ)).comp
      (Linear.rightComp K _ (petalIdem δ fun j => (a j : ℕ))))

include hu h0 hneg hturn in
/-- Every vector is a combination of vectors behind the idempotents up to the level. -/
theorem range_le_colouredRows (a : Fin g → ℕ) : LinearMap.range (v a) ≤ colouredRows v k := by
  classical
  induction hN : ∑ j, a j using Nat.strong_induction_on generalizing a with
  | _ N ih =>
    have hshort : shorterRows v a ≤ colouredRows v k :=
      iSup₂_le fun b hb => ih _ (hN ▸ hb) b rfl
    rintro _ ⟨x, rfl⟩
    choose J hJ1 hJle hJgt using fun j => exists_clasp hu h0 (a j)
    have hsplit : v a x = v a (x ≫ petalTensor J) -
        v a (x ≫ (petalTensor J - 𝟙 (TLCat.of δ (petalSize a)))) := by
      rw [Preadditive.comp_sub, map_sub, Category.comp_id, sub_sub_cancel]
    rw [hsplit]
    refine Submodule.sub_mem _ ?_ (hshort ?_)
    · by_cases hk : ∀ j, a j ≤ k
      · have hJ : petalTensor J = petalIdem δ a := by
          rw [← petalTensor_jonesWenzl]
          exact congrArg petalTensor (funext fun j => hJle j (hk j))
        rw [hJ]
        refine Submodule.mem_iSup_of_mem (fun j => ⟨a j, Nat.lt_succ_of_le (hk j)⟩) ?_
        exact ⟨x, rfl⟩
      · obtain ⟨j, hj⟩ := not_forall.1 hk
        rw [hneg a x _ (isNegligible_petalTensor j (hJgt j (not_le.1 hj)))]
        exact Submodule.zero_mem _
    · have hle : petalTurnSpan δ a ≤
          (shorterRows v a).comap ((v a).comp (Linear.leftComp K _ x)) := by
        refine Submodule.span_le.2 ?_
        rintro _ ⟨X, hX, rfl⟩
        exact hturn a x X hX
      exact hle (petalTensor_sub_id_mem hJ1)

include hu h0 hneg in
/-- The vectors behind one idempotent span at most its vacuum multiplicity. -/
theorem finrank_range_comp_petalIdem_le (hk : 1 ≤ k) (a : Fin g → ℕ) (ha : ∀ j, a j ≤ k) :
    Module.Finite K (LinearMap.range ((v a).comp (Linear.rightComp K _ (petalIdem δ a)))) ∧
      finrank K (LinearMap.range ((v a).comp (Linear.rightComp K _ (petalIdem δ a)))) ≤
        petalMultiplicity k a 0 := by
  classical
  let P : ℕ → Karoubi (TLCat δ) := fun j =>
    if hj : j ≤ k + 1 then idempotentObj (jonesWenzl δ j)
      (isJonesWenzl_jonesWenzl_of_le hu hj).isIdempotentElem
    else (toKaroubi (TLCat δ)).obj (TLCat.of δ 0)
  have hP : ∀ (j : ℕ) (hj : j ≤ k + 1), P j = idempotentObj (jonesWenzl δ j)
      (isJonesWenzl_jonesWenzl_of_le hu hj).isIdempotentElem := fun j hj => dif_pos hj
  have hP0 : P 0 = (toKaroubi (TLCat δ)).obj (TLCat.of δ 0) := (hP 0 (by omega)).trans rfl
  let E : Karoubi (TLCat δ) := ⟨TLCat.of δ (petalSize a), petalIdem δ a,
    petalIdem_comp_self hu ha⟩
  let Z : Karoubi (TLCat δ) := (toKaroubi (TLCat δ)).obj (TLCat.of δ 0)
  have hfin : Module.Finite K ((imageFunctor δ).obj Z ⟶ (imageFunctor δ).obj E) := by
    rw [show Z = P 0 from hP0.symm]
    exact (isSplittingFamily_semisimplification_jonesWenzl hu h0 hP).finite_hom
      ⟨0, Nat.succ_pos k⟩ _
  let Φ : (TLCat.of δ 0 ⟶ TLCat.of δ (petalSize a)) →ₗ[K]
      ((imageFunctor δ).obj Z ⟶ (imageFunctor δ).obj E) :=
    { toFun := fun x => (imageFunctor δ).map (X := Z) (Y := E) ⟨x ≫ petalIdem δ a, by
        show 𝟙 _ ≫ (x ≫ petalIdem δ a) ≫ petalIdem δ a = x ≫ petalIdem δ a
        rw [Category.id_comp, Category.assoc, petalIdem_comp_self hu ha]⟩
      map_add' := fun x y => by
        rw [← Functor.map_add]
        exact congrArg _ (Karoubi.hom_ext _ _ (Preadditive.add_comp ..))
      map_smul' := fun r x => by
        rw [RingHom.id_apply, ← Functor.map_smul]
        exact congrArg _ (Karoubi.hom_ext _ _ (Linear.smul_comp ..)) }
  have hker : ∀ x, Φ x = 0 → v a (x ≫ petalIdem δ a) = 0 := by
    intro x hx
    have hn : IsNegligible (x ≫ petalIdem δ a) := (imageFunctor_map_eq_zero_iff _).1 hx
    rcases isEmpty_or_nonempty (PlanarMatching 0 (petalSize a)) with hD | ⟨⟨D₀⟩⟩
    · rw [show x = 0 from Subsingleton.elim (α := PlanarMatching 0 (petalSize a) →₀ K) _ _,
        Limits.zero_comp, map_zero]
    have hδ : δ ≠ 0 := by simpa using hu 1 le_rfl (by omega)
    have hloop : diagram δ D₀ ≫ diagram δ D₀.reflect =
        δ ^ D₀.loopCount D₀.reflect • 𝟙 (TLCat.of δ 0) := by
      rw [diagram_comp, ← diagram_id, 
        show D₀.comp D₀.reflect = PlanarMatching.id 0 from PlanarMatching.ext (funext fun x =>
          (x.elim Fin.elim0 Fin.elim0))]
    have h := hneg a (diagram δ D₀) (diagram δ D₀.reflect ≫ x ≫ petalIdem δ a)
      (hn.comp_left _)
    rw [← Category.assoc, hloop, Linear.smul_comp, Category.id_comp, map_smul] at h
    exact (smul_eq_zero.1 h).resolve_left (pow_ne_zero _ hδ)
  have hle : LinearMap.ker Φ ≤ LinearMap.ker ((v a).comp (Linear.rightComp K _ (petalIdem δ a))) :=
    fun x hx => hker x hx
  set f := (v a).comp (Linear.rightComp K _ (petalIdem δ a)) with hf
  have : Module.Finite K (TLCat.of δ 0 ⟶ TLCat.of δ (petalSize a)) :=
    Module.Finite.of_basis (basis δ 0 _)
  refine ⟨inferInstance, ?_⟩
  have hdim : finrank K (LinearMap.range f) ≤ finrank K (LinearMap.range Φ) := by
    have h1 := LinearMap.finrank_range_add_finrank_ker f
    have h2 := LinearMap.finrank_range_add_finrank_ker Φ
    have h3 := Submodule.finrank_mono hle
    omega
  refine hdim.trans ((Submodule.finrank_le _).trans ?_)
  have hcount := finrank_hom_petalIdem hu h0 hP hk ha (Nat.zero_le k)
  rw [hP0] at hcount
  exact hcount.le

include hu h0 hneg hturn in
/-- A space spanned by vectors on rows of petals, killing negligibles and shortening turns, has at
most the dimension of the sum of the vacuum multiplicities up to the level. -/
theorem finrank_le_sum_petalMultiplicity (hk : 1 ≤ k)
    (hspan : ⨆ a, LinearMap.range (v a) = ⊤) :
    Module.Finite K V ∧
      finrank K V ≤ ∑ a : Fin g → Fin (k + 1), petalMultiplicity k (fun j => (a j : ℕ)) 0 := by
  classical
  set F : (Fin g → Fin (k + 1)) → Submodule K V := fun a =>
    LinearMap.range ((v fun j => (a j : ℕ)).comp
      (Linear.rightComp K _ (petalIdem δ fun j => (a j : ℕ)))) with hF
  have hF' : ∀ a, Module.Finite K (F a) ∧
      finrank K (F a) ≤ petalMultiplicity k (fun j => (a j : ℕ)) 0 := fun a =>
    finrank_range_comp_petalIdem_le v hu h0 hneg hk _ fun j => Nat.le_of_lt_succ (a j).isLt
  have htop : ⨆ a, F a = ⊤ := by
    refine top_unique (hspan ▸ iSup_le fun a => ?_)
    exact range_le_colouredRows v hu h0 hneg hturn a
  have hsum : ∀ s : Finset (Fin g → Fin (k + 1)), Module.Finite K ↥(s.sup F) ∧
      finrank K ↥(s.sup F) ≤ ∑ a ∈ s, petalMultiplicity k (fun j => (a j : ℕ)) 0 := by
    intro s
    induction s using Finset.induction with
    | empty => rw [Finset.sup_empty]; exact ⟨inferInstance, by simp⟩
    | insert a s ha ih =>
      have := ih.1
      have := (hF' a).1
      rw [Finset.sup_insert, Finset.sum_insert ha]
      exact ⟨inferInstance, (Submodule.finrank_add_le_finrank_add_finrank _ _).trans
        (add_le_add (hF' a).2 ih.2)⟩
  have huniv := hsum Finset.univ
  rw [Finset.sup_univ_eq_iSup, htop] at huniv
  have := huniv.1
  exact ⟨Module.Finite.equiv Submodule.topEquiv, finrank_top K V ▸ huniv.2⟩

end Bound

end Canon.TL

end
