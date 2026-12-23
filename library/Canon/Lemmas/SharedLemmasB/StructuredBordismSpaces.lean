import Canon.CobordismLurie.FibrewiseBounded
import Canon.Lemmas.Bordism.Higher.StrStabilize
import Canon.Tangle.Higher.Tang

/-!
# Embedded bordisms, with and without structure

The library has several spaces of embedded bordisms: in a fixed `ℝ^r × ℝ^d` or in `ℝ^∞ × ℝ^d`,
without structure, with an `(X, E)`-structure or with framings, and bounded over whole extended
simplices or member by member.  The maps that forget a structure compare them.

## Main definitions

* `SharedLemmasB.tangleBordism r e n`: the map from framed tangles to bordisms in `ℝ^∞`.

## Main results

* `SharedLemmasB.exists_pBordStr_iff`: a family in `ℝ^r × ℝ^d` lies under a structured family in
  `ℝ^∞ × ℝ^d` exactly when it has a structure where it is.
* `SharedLemmasB.tangleBordism_eq_iff`: the framings are all that is forgotten.
* `SharedLemmasB.isUnderlying_iff`: tuples without structure lie under exactly those fibrewise
  bounded structured tuples that are bounded over the whole simplex.
-/

open CategoryTheory Opposite Bundle HigherBord CobordismLurie

namespace SharedLemmasB

variable {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)] [FiberBundle F E]
  [VectorBundle ℝ F E]
variable {r n d l m : ℕ} {k : Fin d → ℕ}
variable {K : (Fin d → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}

/-- A structure on a family of bordisms regarded as embedded in `ℝ^(r+1) × ℝ^d` gives one on the
family embedded in `ℝ^r × ℝ^d`. -/
theorem exists_str_of_stabilize (σ : PBordSimplex r n d k l) (τ : StrSimplex F E (r + 1) n d k l)
    (h : τ.toPBordSimplex = σ.stabilize) :
    ∃ τ' : StrSimplex F E r n d k l, τ'.toPBordSimplex = σ := by
  obtain ⟨P, base, hbase, triv, htriv⟩ := τ
  change P = σ.stabilize at h
  subst h
  let ρ : StrSimplex F E (r + 1) n d k l := ⟨σ.stabilize, base, hbase, triv, htriv⟩
  have hsnoc : Continuous fun v : Fin r → ℝ => (Fin.snoc v 0 : Fin (r + 1) → ℝ) :=
    continuous_pi fun i => Fin.lastCases (by simpa using continuous_const)
      (fun i => by simpa using continuous_apply i) i
  have hdrop : ∀ x : Total r d l,
      Total.dropLast ((Fin.snoc x.1 0 : Fin (r + 1) → ℝ), x.2) = x := fun x =>
    Prod.ext (funext fun i => by simp [Total.dropLast]) rfl
  have hmem : ∀ x ∈ σ.M, ((Fin.snoc x.1 0 : Fin (r + 1) → ℝ), x.2) ∈ σ.stabilize.M := fun x hx =>
    ⟨(hdrop x).symm ▸ hx, by simp⟩
  have hvert : ∀ q ∈ verticalBundle σ.M, ((Fin.snoc q.2.1 0 : Fin (r + 1) → ℝ), q.2.2) ∈
      verticalSpace σ.stabilize.M ((Fin.snoc q.1.1 0 : Fin (r + 1) → ℝ), q.1.2) := fun q hq => by
    refine (σ.mem_verticalSpace_stabilize (hmem q.1 hq.1) _).2 ⟨?_, by simp⟩
    simpa [hdrop] using hq.2
  let ι : σ.M → σ.stabilize.M := fun x => ⟨_, hmem x.1 x.2⟩
  have hι : Continuous ι := Continuous.subtype_mk
    ((hsnoc.comp (continuous_fst.comp continuous_subtype_val)).prodMk
      (continuous_snd.comp continuous_subtype_val)) _
  let φ : verticalBundle σ.M → verticalBundle σ.stabilize.M := fun q =>
    ⟨(_, _), hmem q.1.1 q.2.1, hvert q.1 q.2⟩
  have hφ : Continuous φ := by
    refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
    · exact (hsnoc.comp (continuous_fst.comp (continuous_fst.comp continuous_subtype_val))).prodMk
        (continuous_snd.comp (continuous_fst.comp continuous_subtype_val))
    · exact (hsnoc.comp (continuous_fst.comp (continuous_snd.comp continuous_subtype_val))).prodMk
        (continuous_snd.comp (continuous_snd.comp continuous_subtype_val))
  exact ⟨StrSimplex.ofContinuous σ (fun x => base (ι x)) (hbase.comp hι)
    (fun x => (LinearEquiv.ofEq _ _ (congrArg (verticalSpace σ.M) (hdrop x.1).symm)).trans
      ((σ.verticalSpaceStabilize (ι x)).symm.trans (triv (ι x)))) (ρ.continuous_triv.comp hφ), rfl⟩

/-- A family of bordisms in `ℝ^r × ℝ^d` lies under a simplex of the space of bordisms in
`ℝ^∞ × ℝ^d` with an `(X, E)`-structure exactly when it has an `(X, E)`-structure in
`ℝ^r × ℝ^d`. -/
theorem exists_pBordStr_iff (σ : ((PBordV r n d).obj K).obj L) :
    (∃ p : ((PBordStr F E n d).obj K).obj L,
        PBord.intervals (((PBordStr.forget F E n d).app K).app L p) = σ.I ∧
          PBord.total (((PBordStr.forget F E n d).app K).app L p) = Total.toInf '' σ.M) ↔
      ∃ τ : StrSimplex F E r n d (fun i => (K.unop i).len) L.unop.len, τ.toPBordSimplex = σ := by
  constructor
  · rintro ⟨p, hI, hM⟩
    have key : ∀ r', r ≤ r' →
        ∀ τ : StrSimplex F E r' n d (fun i => (K.unop i).len) L.unop.len, τ.I = σ.I →
          Total.toInf '' τ.M = Total.toInf '' σ.M →
            ∃ τ' : StrSimplex F E r n d (fun i => (K.unop i).len) L.unop.len,
              τ'.toPBordSimplex = σ := by
      intro r' h
      induction r', h using Nat.le_induction with
      | base =>
        exact fun τ hI hM =>
          ⟨τ, PBordSimplex.ext hI (Total.toInf_injective.image_injective hM)⟩
      | succ r' h ih =>
        intro τ hI hM
        obtain ⟨ρ, hρI, hρM⟩ := PBordSimplex.exists_toInf_image_eq h σ
        obtain ⟨τ', rfl⟩ := exists_str_of_stabilize ρ τ (PBordSimplex.ext (hI.trans hρI.symm)
          (Total.toInf_injective.image_injective
            (hM.trans (hρM.symm.trans ρ.toInf_image_stabilize.symm))))
        exact ih τ' hρI hρM
    obtain ⟨r', τ, hτI, hτG⟩ := p.2
    obtain ⟨τ₁, h₁I, h₁G⟩ := τ.exists_graphInf_eq (le_max_left r' r)
    refine key _ (le_max_right r' r) τ₁ (h₁I.trans (hτI.trans hI)) ?_
    rw [← τ₁.image_graphInf, h₁G, hτG]
    exact hM
  · rintro ⟨τ, rfl⟩
    exact ⟨⟨(τ.I, τ.graphInf), r, τ, rfl, rfl⟩, rfl, τ.image_graphInf⟩

/-- The bordisms in `ℝ^∞ × ℝ^(e+n)` under the framed tangles in `ℝ^r × ℝ^e × ℝ^n`: the framings
are forgotten and vectors of `ℝ^r` are extended by zero. -/
noncomputable def tangleBordism (r e n : ℕ) : HigherTangle.Tang r e n ⟶ PBord n (e + n) where
  app K :=
    { app := fun L => TypeCat.ofHom fun σ =>
        ⟨(σ.I, Total.toInf '' σ.M), r, σ.toPBordSimplex, rfl, rfl⟩
      naturality := fun L L' f => by
        ext σ : 3
        exact Subtype.ext (Prod.ext rfl
          (Total.toInf_image_preimage_map f.unop.toOrderHom σ.M)) }
  naturality K K' g := by
    ext L σ : 4
    exact Subtype.ext (Prod.ext rfl (Total.toInf_image_inter σ.M _))

/-- Two families of framed tangles have the same underlying bordisms exactly when they differ at
most in their framings. -/
theorem tangleBordism_eq_iff {e : ℕ} {K : (Fin (e + n) → SimplexCategory)ᵒᵖ}
    (σ τ : ((HigherTangle.Tang r e n).obj K).obj L) :
    ((tangleBordism r e n).app K).app L σ = ((tangleBordism r e n).app K).app L τ ↔
      σ.toPBordSimplex = τ.toPBordSimplex := by
  constructor
  · intro h
    have h' : ((σ.I, Total.toInf '' σ.M) : _ × Set (TotalInf (e + n) L.unop.len)) =
        (τ.I, Total.toInf '' τ.M) := congrArg Subtype.val h
    exact PBordSimplex.ext (congrArg Prod.fst h')
      (Total.toInf_injective.image_injective (congrArg Prod.snd h'))
  · intro h
    exact Subtype.ext (congrArg (fun ρ : PBordSimplex r n (e + n) _ _ =>
      (ρ.I, Total.toInf '' ρ.M)) h)

/-- The manifolds under a fibrewise bounded tuple of structured bordisms form a tuple of disjoint
bordisms without structure exactly when the structured tuple comes from one that is bounded over
the whole extended simplex and lies over the tuple without structure. -/
theorem isUnderlying_iff (p : (((PBordGamma n d).obj m).obj K).obj L)
    (q : (((PBordStrFibGamma F E n d).obj m).obj K).obj L) :
    (PBordGamma.intervals p = q.1.1 ∧
        ∀ β, PBordGamma.total p β = GraphInf.support F E (q.1.2 β)) ↔
      ∃ s : (((HigherBord.PBordStrGamma F E n d).obj m).obj K).obj L,
        (((HigherBord.PBordStrGamma.forget F E n d).app m).app K).app L s = p ∧
          (((CobordismLurie.PBordStrGamma.toFib F E n d).app m).app K).app L s = q := by
  constructor
  · rintro ⟨hI, hM⟩
    obtain ⟨⟨r, h⟩, hdisj⟩ := q.2
    refine ⟨⟨q.1, ⟨r, fun β => ?_⟩, hdisj⟩, PBordGamma.ext hI.symm (funext fun β => (hM β).symm),
      Subtype.ext rfl⟩
    obtain ⟨σ, hσI, hσG⟩ := h β
    obtain ⟨⟨r', h'⟩, -⟩ := p.2
    obtain ⟨ρ, -, hρM⟩ := h' β
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 ρ.isBounded
    have hb : Bornology.IsBounded (Prod.fst '' σ.M) := by
      refine isBounded_iff_forall_norm_le.2 ⟨max C 0, ?_⟩
      rintro v ⟨x, hx, rfl⟩
      refine (pi_norm_le_iff_of_nonneg (le_max_right C 0)).2 fun i => ?_
      have hmem : Total.toInf x ∈ PBordGamma.total p β := by
        rw [hM β, ← hσG, GraphInf.support, σ.image_graphInf]
        exact ⟨x, hx, rfl⟩
      obtain ⟨y, hy, hyx⟩ : Total.toInf x ∈ Total.toInf '' ρ.M := hρM.symm ▸ hmem
      have hi : extendZero r' y.1 i = x.1 i :=
        (congrFun (congrArg Prod.fst hyx) i.1).trans (dif_pos i.2)
      rw [← hi]
      by_cases h : i.1 < r'
      · rw [extendZero, dif_pos h]
        exact ((norm_le_pi_norm y.1 _).trans (hC _ ⟨y, hy, rfl⟩)).trans (le_max_left C 0)
      · rw [extendZero, dif_neg h, norm_zero]
        exact le_max_right C 0
    exact ⟨⟨⟨σ.I, σ.M, σ.subset_box, hb, σ.isClosed, σ.proper, σ.submersion, σ.cut_submersive⟩,
      σ.base, σ.continuous_base, σ.triv, σ.isHomeomorph_triv⟩, hσI, hσG⟩
  · rintro ⟨s, rfl, rfl⟩
    exact ⟨rfl, fun _ => rfl⟩

end SharedLemmasB
