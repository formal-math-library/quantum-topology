/-
Inner fibrations of families of objects over singular manifolds.
-/
import Canon.Lemmas.StratifiedFactorization.MembersExtension
import Canon.Lemmas.Topology.Conical.FamilyThreads

/-!
# Families of objects form an inner fibration over families of singular manifolds

A marking of a face of an inner horn simplex that is not in the horn is marked at the first and
the last vertex, so it is the restriction of exactly one marking of the simplex.  An inner horn
of families of objects is therefore filled by filling it marking by marking.  So is a horn at the
last vertex, if the members that live up to the vertex before live up to the last.

## Main results

* `BManifold.exists_hornFiller`
* `BManifold.innerFibration_toBase`
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial SSet Topology
  InfinityCat Topology.SnglrFam

noncomputable section

namespace BManifold

section Covered

variable {O M C E W : SSet.{1}} {π : M ⟶ O} {mem : M ⟶ C} {f : E ⟶ C} {τ : W ⟶ O}
  {W₀ : W.Subcomplex} {ι : Type 1} {μ : ι → (W ⟶ M)}

open Classical in
/-- If each marked member outside `W₀` lies on exactly one of a family of marked members over
all of `W`, and maps on `W₀` fill on each of these, then maps into families extend from `W₀`. -/
theorem exists_extension_of_covered (hμ : ∀ T, μ T ≫ π = τ)
    (hex : ∀ {d} (w : (markedOver π τ : SSet.{1}).obj d), w.1.1 ∉ W₀.obj d →
      ∃! T, (μ T).app d w.1.1 = w.1.2)
    (hfill : ∀ T (s : (W₀ : SSet.{1}) ⟶ E), s ≫ f = W₀.ι ≫ μ T ≫ mem →
      ∃ G : W ⟶ E, W₀.ι ≫ G = s ∧ G ≫ f = μ T ≫ mem)
    (x₀ : (W₀ : SSet.{1}) ⟶ alongMembers π mem f)
    (h : x₀ ≫ alongMembers.toBase π mem f = W₀.ι ≫ τ) :
    ∃ x : W ⟶ alongMembers π mem f, x ≫ alongMembers.toBase π mem f = τ ∧ W₀.ι ≫ x = x₀ := by
  let g₀ := memberValue π mem f τ W₀ x₀ h
  have hg₀ := memberValue_over π mem f τ W₀ x₀ h
  let ν : ∀ T, (W₀ : SSet.{1}) ⟶
      ((markedOver π τ ⊓ W₀.preimage (fst W M) : (W ⊗ M).Subcomplex) : SSet.{1}) := fun T =>
    Subcomplex.lift (W₀.ι ≫ lift (𝟙 W) (μ T)) (by
      rintro d _ ⟨u, rfl⟩
      exact ⟨(ConcreteCategory.congr_hom (congr_app (hμ T) d) u.1 :), u.2⟩)
  choose G hG₀ hG₁ using fun T => hfill T (ν T ≫ g₀) (by rw [Category.assoc, hg₀]; rfl)
  let val : ∀ d, (markedOver π τ : SSet.{1}).obj d → E.obj d := fun d w =>
    if hw : w.1.1 ∈ W₀.obj d then g₀.app d ⟨w.1, w.2, hw⟩
    else (G (hex w hw).exists.choose).app d w.1.1
  have hval : ∀ {d} T (w : (markedOver π τ : SSet.{1}).obj d),
      (μ T).app d w.1.1 = w.1.2 → val d w = (G T).app d w.1.1 := fun {d} T w hT => by
    by_cases hw : w.1.1 ∈ W₀.obj d
    · refine (dif_pos hw).trans ?_
      refine Eq.trans ?_ (ConcreteCategory.congr_hom (congr_app (hG₀ T) d) ⟨_, hw⟩).symm
      exact congrArg (g₀.app d) (Subtype.ext (Prod.ext rfl hT.symm))
    · refine (dif_neg hw).trans ?_
      rw [(hex w hw).unique (hex w hw).exists.choose_spec hT]
  let g : (markedOver π τ : SSet.{1}) ⟶ E :=
    { app := fun d => ↾val d
      naturality := fun d d' η => by
        refine ConcreteCategory.hom_ext _ _ fun w => ?_
        change val d' ((markedOver π τ : SSet.{1}).map η w) = E.map η (val d w)
        by_cases hw : w.1.1 ∈ W₀.obj d
        · dsimp only [val]
          rw [dif_pos hw, dif_pos (show ((markedOver π τ : SSet.{1}).map η w).1.1 ∈ _ from
            W₀.map η hw)]
          exact NatTrans.naturality_apply g₀ η ⟨w.1, w.2, hw⟩
        · obtain ⟨T, hT, -⟩ := hex w hw
          rw [hval T w hT, hval T ((markedOver π τ : SSet.{1}).map η w)
            ((NatTrans.naturality_apply (μ T) η w.1.1).trans (congrArg (M.map η) hT))]
          exact NatTrans.naturality_apply (G T) η w.1.1 }
  refine exists_extension_of_memberValue π mem f τ W₀ x₀ h g ?_ ?_
  · refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun w => ?_
    change f.app d (val d w) = mem.app d w.1.2
    by_cases hw : w.1.1 ∈ W₀.obj d
    · dsimp only [val]
      rw [dif_pos hw]
      exact ConcreteCategory.congr_hom (congr_app hg₀ d) ⟨w.1, w.2, hw⟩
    · obtain ⟨T, hT, -⟩ := hex w hw
      rw [hval T w hT]
      exact (ConcreteCategory.congr_hom (congr_app (hG₁ T) d) w.1.1).trans
        (congrArg (mem.app d) hT)
  · refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun w => ?_
    exact dif_pos w.2.2

end Covered

variable {E : SSet.{1}} {f : E ⟶ snglrNerve} {n : ℕ} {i : Fin (n + 2)}

/-- Horns of families of objects over a simplex of families have fillers when those of objects do,
if the members that live up to a vertex other than that of the horn live up to the last. -/
theorem exists_hornFiller (h0 : 0 < i) (hf : ∀ (s : (Λ[n + 1, i] : SSet.{1}) ⟶ E) τ,
      s ≫ f = Λ[n + 1, i].ι ≫ τ → ∃ σ : Δ[n + 1] ⟶ E, Λ[n + 1, i].ι ≫ σ = s ∧ σ ≫ f = τ)
    (t : snglrTensorNerve _⦋n + 1⦌) {b : Fin (n + 2)} (hb : b ≠ i)
    (ht : ∀ j, indexMap t (a := ⟨0⟩) (b := ⟨b⟩) (Fin.zero_le _) j ≠ none →
      indexMap t (a := ⟨0⟩) (b := ⟨Fin.last _⟩) (Fin.zero_le _) j ≠ none)
    (σ₀ : (Λ[n + 1, i] : SSet.{1}) ⟶ alongMembers snglrMarkedNerve.forget snglrMarkedNerve.member f)
    (h : σ₀ ≫ alongMembers.toBase snglrMarkedNerve.forget snglrMarkedNerve.member f =
      Λ[n + 1, i].ι ≫ SSet.yonedaEquiv.symm t) :
    ∃ σ : Δ[n + 1] ⟶ alongMembers snglrMarkedNerve.forget snglrMarkedNerve.member f,
      σ ≫ alongMembers.toBase _ _ f = SSet.yonedaEquiv.symm t ∧ Λ[n + 1, i].ι ≫ σ = σ₀ := by
  refine exists_extension_of_covered
    (μ := fun T : {T : snglrMarkedNerve _⦋n + 1⦌ // snglrMarkedNerve.forget.app _ T = t} =>
      SSet.yonedaEquiv.symm T.1) (fun T => ?_) (fun {d} w hw => ?_) (fun T s hs => ?_) σ₀ h
  · refine SSet.yonedaEquiv.injective ((SSet.yonedaEquiv_comp _ _).trans ?_)
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact T.2
  · let θ := (stdSimplex.objEquiv w.1.1).op
    have hhit : ∀ l, l ≠ i → ∃ v, θ.unop.toOrderHom v = l := fun l hl => by
      by_contra hne
      obtain ⟨⟨d⟩⟩ := d
      exact hw ((mem_horn_iff_notMem_range _ i).2 ⟨l, hl, hne⟩)
    have hfirst : θ.unop.toOrderHom 0 = 0 := by
      obtain ⟨v, hv⟩ := hhit 0 h0.ne
      exact le_antisymm (hv ▸ θ.unop.toOrderHom.monotone (Fin.zero_le v)) (Fin.zero_le _)
    obtain ⟨T, ⟨hT, hT'⟩, hu⟩ :=
      existsUnique_thread_of_first (σ := t) θ hfirst (hhit b hb) ht w.1.2 w.2
    exact ⟨⟨T, hT⟩, hT', fun T' hT'' => Subtype.ext (hu T'.1 ⟨T'.2, hT''⟩)⟩
  · exact hf s _ hs

/-- Families of objects lie over families of singular manifolds by an inner fibration, when
their objects lie over singular manifolds by one. -/
theorem innerFibration_toBase (f : E ⟶ snglrNerve) [InnerFibration f] :
    InnerFibration (alongMembers.toBase snglrMarkedNerve.forget snglrMarkedNerve.member f) := by
  rw [innerFibration_iff]
  rintro _ _ _ ⟨i, h0, hn⟩
  constructor
  intro σ₀ τ sq
  obtain ⟨t, rfl⟩ := SSet.yonedaEquiv.symm.surjective τ
  have := mem_innerFibrations f _ (horn_ι_mem_innerHornInclusions h0 hn)
  obtain ⟨σ, hσ, hσ'⟩ := exists_hornFiller h0
    (fun s τ hs => have sq := CommSq.mk hs; ⟨sq.lift, sq.fac_left, sq.fac_right⟩) t hn.ne'
    (fun _ h => h) σ₀ sq.w
  exact ⟨⟨⟨σ, hσ', hσ⟩⟩⟩

end BManifold
