/-
Tags between upward and downward strands in the spider of SL_n.
-/
import Canon.Lemmas.WebCategory.CKM.Zigzags

/-!
# Tags as an identification of `k⁻` with `(n - k)⁺`

* `Skein.CKM.cotag_tag`: a cotag followed by a tag is the identity.
* `Skein.CKM.cupDown_cotag`: the cup below `k⁻ ⊗ k⁺` is a sign times the split of `n`.
* `Skein.CKM.capDown_tag`: the cap above `k⁻ ⊗ k⁺` is a sign times the merge into `n`.
-/

universe u

open PresentedBicategory QuantumGroup Skein Skein.PlanarWebSignature Skein.PlanarWebCategory

namespace Skein.CKM

variable {n : ℕ} {K : Type u} [CommRing K] (v : Kˣ)

/-- The legs of a tag pointing away from it, in the first position. -/
theorem legs_tagOut_zero (k : Label n) :
    (signature n).legs ⟨.tagOut k, 0⟩ = [upward k, upward k.compl] := by
  simp [signature, VertexKind.baseLegs]

/-- The legs of a tag pointing into it, in the first position. -/
theorem legs_tagIn_zero (k : Label n) :
    (signature n).legs ⟨.tagIn k, 0⟩ = [downward k, downward k.compl] := by
  simp [signature, VertexKind.baseLegs]

/-- Moving an outgoing tag to the other side of its arc. -/
theorem tagOut_switch (k : Label n) :
    DiagEq (relations n v) [] [upward k, upward k.compl]
      (layer K [] (.vertex (S := signature n) ⟨.tagOut k, 0⟩) [])
      ((-1 : K) ^ (k.1 * (n - k.1)) •
        layer K [] (.vertex (S := signature n) ⟨.tagOut k.compl, 1⟩) []) := by
  have h0 := cup_bendLeft (rel := relations n v) (K := K) (legs_tagOut_zero k)
  have h1 := cup_bendLeft (rel := relations n v) (K := K) (legs_tagOut k)
  rw [← cotagWebRight_eq_bendLeft] at h1
  have hcup : layer K [] (.cup (upward k)) [] ∈ webSpan K [] [upward k, downward k] :=
    layer_mem_webSpan rfl rfl
  have e := (DiagEq.refl (rel := relations n v) hcup).mul
    ((cotag_switch (K := K) v k).whisk [upward k] [])
  rw [map_smul, mul_smul_comm] at e
  exact h0.symm.trans (e.trans (h1.smul _))

/-- Moving an incoming tag to the other side of its arc. -/
theorem tagIn_switch (k : Label n) :
    DiagEq (relations n v) [] [downward k, downward k.compl]
      (layer K [] (.vertex (S := signature n) ⟨.tagIn k, 0⟩) [])
      ((-1 : K) ^ (k.1 * (n - k.1)) •
        layer K [] (.vertex (S := signature n) ⟨.tagIn k.compl, 1⟩) []) := by
  have h0 := cup_bendLeft (rel := relations n v) (K := K) (legs_tagIn_zero k)
  have h1 := cup_bendLeft (rel := relations n v) (K := K) (legs_tagIn k)
  rw [← tagWebRight_eq_bendLeft] at h1
  have hsw : DiagEq (relations n v) [upward k] [downward k.compl] (tagWeb K k)
      ((-1 : K) ^ (k.1 * (n - k.1)) • tagWebRight K k) := by
    refine baseRelation_diagEq v (.switchTag k) ?_ (Submodule.smul_mem _ _ (tagWebRight_mem_webSpan k))
    exact mul_mem_cells (y := [upward k, downward k, downward k.compl])
      (layer_mem_webSpan rfl (by simp [Piece.cod, signature, VertexKind.baseLegs]; rfl))
      (layer_mem_webSpan rfl rfl)
  have hcup : layer K [] (.cup (downward k)) [] ∈ webSpan K [] [downward k, upward k] :=
    layer_mem_webSpan rfl rfl
  have e := (DiagEq.refl (rel := relations n v) hcup).mul (hsw.whisk [downward k] [])
  rw [map_smul, mul_smul_comm] at e
  exact h0.symm.trans (e.trans (h1.smul _))

/-- A cup below `k⁻ ⊗ k⁺` with a cotag on `k⁻` is a sign times the split of `n`. -/
theorem cupDown_cotag (k : Label n) :
    DiagEq (relations n v) [] [upward k.compl, upward k]
      (layer K [] (.cup (downward k)) [] * whisk K [] [upward k] (cotagWebRight K k))
      ((-1 : K) ^ (k.1 * (n - k.1)) • splitWeb K k.compl.1 k.1) := by
  have h1 := cup_turn (rel := relations n v) (K := K) (legs_tagOut k)
  rw [← cotagWebRight_eq_bendLeft] at h1
  have ht : (signature n).turn (⟨.tagOut k.compl, 1⟩ : Vertex n) = ⟨.tagOut k.compl, 0⟩ := by
    simp [signature]; rfl
  rw [ht] at h1
  have h2 := tagOut_switch (K := K) v k.compl
  have h3 := splitWeb_compl (K := K) v k.compl
  rw [Label.compl_compl] at h2 h3
  have e : k.compl.1 * (n - k.compl.1) = k.1 * (n - k.1) := by
    change (n - k.1) * (n - (n - k.1)) = _
    rw [Nat.sub_sub_self k.2.2.le, Nat.mul_comm]
  rw [e] at h2
  exact h1.trans (h2.trans (h3.symm.smul _))

/-- A cap above `k⁻ ⊗ k⁺` with a tag below `k⁻` is a sign times the merge into `n`. -/
theorem capDown_tag (k : Label n) :
    DiagEq (relations n v) [upward k.compl, upward k] []
      (whisk K [] [upward k] (tagWebRight K k.compl) * layer K [] (.cap (downward k)) [])
      ((-1 : K) ^ (k.1 * (n - k.1)) • mergeWeb K k.compl.1 k.1) := by
  have h1 := bend_cap (rel := relations n v) (K := K) (legs_tagIn k.compl)
  rw [← tagWebRight_eq_bendLeft, Label.compl_compl] at h1
  have ht : (signature n).turn (⟨.tagIn k, 1⟩ : Vertex n) = ⟨.tagIn k, 0⟩ := by
    simp [signature]; rfl
  rw [ht] at h1
  have hsw : DiagEq (relations n v) [upward k] [downward k.compl] (tagWeb K k)
      ((-1 : K) ^ (k.1 * (n - k.1)) • tagWebRight K k) := by
    refine baseRelation_diagEq v (.switchTag k) ?_ (Submodule.smul_mem _ _ (tagWebRight_mem_webSpan k))
    exact mul_mem_cells (y := [upward k, downward k, downward k.compl])
      (layer_mem_webSpan rfl (by simp [Piece.cod, signature, VertexKind.baseLegs]; rfl))
      (layer_mem_webSpan rfl rfl)
  have hcap : layer K [] (.cap (upward k.compl)) [] ∈
      webSpan K [upward k.compl, downward k.compl] [] := layer_mem_webSpan rfl rfl
  have e := ((hsw.whisk [upward k.compl] []).mul (DiagEq.refl (rel := relations n v) hcap))
  rw [map_smul, smul_mul_assoc, ← mergeWeb_compl] at e
  exact h1.trans e

/-- A cotag followed by a tag on the opposite side of the picture is the identity. -/
theorem cotag_tag (k : Label n) :
    DiagEq (relations n v) [downward k] [downward k]
      (cotagWebRight K k * tagWebRight K k.compl) 1 := by
  have hc := k.compl_compl
  set s : K := (-1 : K) ^ (k.1 * (n - k.1))
  have hs : s * s = 1 := by rw [← pow_add, ← two_mul, pow_mul]; simp
  have htag : tagWebRight K k.compl ∈ webSpan K [upward k.compl] [downward k] := by
    have h := tagWebRight_mem_webSpan (K := K) k.compl
    rwa [hc] at h
  have hcot : cotagWebRight K k ∈ webSpan K [downward k] [upward k.compl] := cotagWebRight_mem k
  -- the cup of `(n - k)⁺` with both ends changed is the cup of `k⁻`
  have hC : DiagEq (relations n v) [] [downward k, upward k]
      (layer K [] (.cup (downward k)) [] *
        whisk K [] [upward k] (cotagWebRight K k * tagWebRight K k.compl))
      (layer K [] (.cup (downward k)) []) := by
    have e1 := (cupDown_cotag (K := K) v k).mul
      (DiagEq.refl (rel := relations n v) (whisk_mem [] [upward k] htag rfl rfl))
    have hsp : splitWeb K k.compl.1 k.1 = layer K [] (.cup (upward k.compl)) [] *
        whisk K [upward k.compl] [] (cotagWebRight K k.compl) := by
      have h1 := k.compl.2
      have h2 : k.compl.1 + k.1 = n := Nat.sub_add_cancel k.2.2.le
      rw [splitWeb, if_neg (by omega), dif_pos ⟨k.compl.2.1, k.2.1⟩, dif_neg (by omega),
        dif_pos ⟨h1.2, k.2.2⟩]
    have hcot' : cotagWebRight K k.compl ∈ webSpan K [downward k.compl] [upward k] := by
      have h := cotagWebRight_mem (K := K) k.compl
      rwa [hc] at h
    have hcup : layer K [] (.cup (upward k.compl)) [] ∈
        webSpan K [] [upward k.compl, downward k.compl] := layer_mem_webSpan rfl rfl
    have e2 := (DiagEq.refl (rel := relations n v) hcup).mul
      (diagEq_exchange (rel := relations n v) hcot' htag).symm
    -- move the tag to the other end
    have t0 := cup_turn (rel := relations n v) (K := K) (legs_tagIn k.compl)
    rw [← tagWebRight_eq_bendLeft, hc] at t0
    have ht : (signature n).turn (⟨.tagIn k, 1⟩ : Vertex n) = ⟨.tagIn k, 0⟩ := by
      simp [signature]; rfl
    rw [ht] at t0
    have t1 := cup_bendLeft (rel := relations n v) (K := K) (legs_tagIn k)
    rw [← tagWebRight_eq_bendLeft] at t1
    have t2 := t0.trans ((tagIn_switch (K := K) v k).trans (t1.symm.smul s))
    have hcot'' : whisk K [downward k] [] (cotagWebRight K k.compl) ∈
        webSpan K [downward k, downward k.compl] [downward k, upward k] :=
      whisk_mem _ _ hcot' rfl rfl
    have e3 := t2.mul (DiagEq.refl (rel := relations n v) hcot'')
    have hcupd : layer K [] (.cup (downward k)) [] ∈ webSpan K [] [downward k, upward k] :=
      layer_mem_webSpan rfl rfl
    have e4 := ((DiagEq.refl (rel := relations n v) hcupd).mul
      ((tag_cotag (K := K) v k).whisk [downward k] [])).smul (s * s)
    refine ((DiagEq.of_eq ?_ ?_).trans (e1.trans (DiagEq.of_eq e1.mem_right ?_))).trans
      (((e2.smul s).trans (DiagEq.of_eq (e2.smul s).mem_right ?_)).trans ((e3.smul s).trans
        ((DiagEq.of_eq (e3.smul s).mem_right ?_).trans (e4.trans
          (DiagEq.of_eq e4.mem_right ?_)))))
    · exact mul_mem_cells hcupd (whisk_mem _ _ (mul_mem_cells hcot htag) rfl rfl)
    · simp [map_mul, mul_assoc]
    · rw [hsp, smul_mul_assoc]
      simp [mul_assoc, s]
    · rw [mul_assoc, show (signature n).dual (downward k.compl) = upward k.compl from
        Prod.ext rfl (neg_neg _)]
    · simp [smul_smul, map_mul, mul_assoc]
    · simp [hs]
  have hT : cotagWebRight K k * tagWebRight K k.compl ∈ webSpan K [downward k] [downward k] :=
    mul_mem_cells hcot htag
  have hcap : layer K [] (.cap (upward k)) [] ∈ webSpan K [upward k, downward k] [] :=
    layer_mem_webSpan rfl rfl
  have hcup : layer K [] (.cup (downward k)) [downward k] ∈
      webSpan K [downward k] ([downward k] ++ [upward k, downward k]) := layer_mem_webSpan rfl rfl
  have hz := diagEq_zigzagLeft (relations n v) (K := K) (downward k)
  have hd : (signature n).dual (downward k) = upward k := Prod.ext rfl (neg_neg _)
  rw [hd] at hz
  have a1 := hz.mul (DiagEq.refl (rel := relations n v) hT)
  have a2 := (DiagEq.refl (rel := relations n v) hcup).mul
    (diagEq_exchange (rel := relations n v) hcap hT).symm
  have a3 := (hC.whisk [] [downward k]).mul
    (DiagEq.refl (rel := relations n v) (whisk_mem [downward k] [] hcap rfl rfl))
  refine ((DiagEq.of_eq hT (one_mul _).symm).trans (a1.symm.trans (DiagEq.of_eq a1.mem_left ?_))).trans
    (a2.trans ((DiagEq.of_eq a2.mem_right ?_).trans (a3.trans
      ((DiagEq.of_eq a3.mem_right ?_).trans hz))))
  · simp [mul_assoc, whisk_layer]
  · simp [map_mul, whisk_whisk, whisk_layer, mul_assoc]
  · simp [whisk_layer]

end Skein.CKM
